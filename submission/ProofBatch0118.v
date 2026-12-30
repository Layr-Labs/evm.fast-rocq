From Candidate Require Import ProofBatch0011 ProofBatch0087 ProofBatch0051 ProofBatch0010 ProofBatch0036 ProofBatch0054 ProofBatch0003 ProofBatch0000 ProofBatch0013 ProofBatch0006 ProofBatch0018 ProofBatch0007 ProofBatch0002 ProofBatch0012 ProofBatch0001 ProofBatch0021 ProofBatch0028 ProofBatch0025 ProofBatch0004 ProofBatch0014 ProofBatch0009 ProofBatch0005 ProofBatch0029 ProofBatch0046 ProofBatch0024 ProofBatch0022 ProofBatch0020 ProofBatch0052 ProofBatch0061 ProofBatch0075 ProofBatch0026 ProofBatch0038 ProofBatch0041 ProofBatch0035 ProofBatch0050 ProofBatch0043 ProofBatch0034 ProofBatch0078 ProofBatch0069 ProofBatch0047 ProofBatch0039 ProofBatch0076 ProofBatch0074 ProofBatch0053 ProofBatch0032 ProofBatch0049 ProofBatch0037 ProofBatch0095 ProofBatch0077 ProofBatch0064 ProofBatch0063 ProofBatch0084 ProofBatch0045 ProofBatch0055 ProofBatch0073 ProofBatch0070 ProofBatch0056 ProofBatch0068 ProofBatch0040 ProofBatch0044 ProofBatch0059 ProofBatch0067 ProofBatch0060 ProofBatch0117 ProofBatch0023 ProofBatch0065 ProofBatch0072 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0057 ProofBatch0042 ProofBatch0091 ProofBatch0081 ProofBatch0106 ProofBatch0066 ProofBatch0058 ProofBatch0090 ProofBatch0082 ProofBatch0089 ProofBatch0080 ProofBatch0062 ProofBatch0083 ProofBatch0017 ProofBatch0019 ProofBatch0092 ProofBatch0088 ProofBatch0071 ProofBatch0079 ProofBatch0086 ProofBatch0085 ProofBatch0116 ProofBatch0101 ProofBatch0093.
From Galette.HOL.src.n_bit Require alignment words.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require List Relations ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcEz.
Import Qae QbIx QaWI QbIt QbIw Qbc Qdg.
Import alignment.
Import QuT Qbw QaX.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbIr QbIv QbIh QwB QuT QbIw QbIu Qac QaNP.
Local Opaque evaluate Yh guestAst Yi.
Local Definition Yhmg:prog 64:=Store(increment(strlit "tx")(n2w 0))(loc "t").
Local Definition Yhmh:prog 64:=If(Cmp asm.NotEqual(RField 0(loc "top"))(Const(n2w 1)))(Raise(strlit "TxErr")(Const(n2w 3)))Skip.
Theorem Yhmi {F}(s b:state 64 F)tx tag:code s=Yh ->caller_path(Yfd "lst")YbD1 b YPl s ->Ya b(strlit "tx")tx ->Ya b(strlit "t")tag ->Yj b tx 0=Word tag.
Proof.
intros C Path Tx Tag;pose proof(Y41 _ _ _ _ _ Path)as P.
change(follows_route[seq_second;seq_second;seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second;seq_second]YPl s YbD1 b)in P.
do 7(let q:=fresh "q" in let u:=fresh "u" in destruct P as(q&u& [= <-] &_&P)).
change(follows_route[seq_second;seq_second](Seq Yhmg(Seq Yhmh YbD1))u5 YbD1 b)in P.
destruct P as(q&after_store& [= <-] &StoreEdge&q' &v& [= <-] &GuardEdge&_& ->).
inversion StoreEdge;subst;inversion GuardEdge;subst.
match goal with A:evaluate(Yhmg,?before)=(None,?post),B:evaluate(Yhmh,?post)=(None,b) |- _=>rename A into Put;rename B into Check end.
pose proof(YcQo _ _ _ _ _ Check)as B.
subst b.
destruct(Ybl _ _ _ _ Put)as(Loc&G).
unfold Ya in Tx,Tag;rewrite Loc in Tx,Tag.
destruct(YbK _ after_store _(loc "t")_ tag(Ybe _ _ tx(n2w 0)Tx)Tag Put)as(_&Cell&_).
exact Cell.
Qed.
End QcEz.
Module QcF0.
Import Qab.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QdJ Qa1C Qik Qcf QQJ Qa5n Qdd Qfv QaO.
Import alignment.
Import QaXR QbIr QbIs Qah0 Qe8 QaX Qbw Qkg QbIu QbIx Qcf QuT.
Local Abbreviation choice:=(Seq Y7d(Seq Yflf Yflg)).
Local Opaque evaluate Yh guestAst.
Local Example choice_scoped:prefix_target Y2c[strlit "t";strlit "tx"]YJo=Some choice.
Proof. reflexivity. Qed.
Local Lemma Yhmj {F}:@Yflv 8 F(before_mark Y2c YJo).
Proof.
cbv[YJo YbD1 YPl YbCz YbD0 prefix_target Yfd Y2c YyW Yi guestFn_decode_transaction_rlp body before_mark].
repeat first[apply ProofBatch0087.QbIu.prefix_read;reflexivity|apply ProofBatch0087.QbIu.prefix_store;split;vm_compute;discriminate||reflexivity|apply ProofBatch0087.QbIu.prefix_seq;[reflexivity| |]|apply ProofBatch0087.QbIu.prefix_if|apply ProofBatch0087.QbIu.prefix_decl;[discriminate|]|apply ProofBatch0087.QbIu.prefix_framed_call;[lia|first[exact(@Ycrc F)|exact(@Ycrb F)|exact(@YbBQ F)|exact(@Ycrd F)]]|apply ProofBatch0087.QbIu.prefix_bind;[lia|discriminate|exact(@Ycre F)|]].
Qed.
Theorem Yhmk {F}(en b:state 64 F)tx hp fp sp:mapped en ->Ya en(strlit "tx")tx ->aligned 3 tx ->YaK en hp fp sp ->Ybz hp fp sp ->w2n tx+400<=w2n hp ->caller_path Y2c choice b YJo en ->Yj b tx 0=Yj en tx 0/\FLOOKUP(locals b)(strlit "t")=FLOOKUP(locals en)(strlit "t").
Proof.
intros M T A P O Fit Route;split.
- destruct(YfJ _ _ _ _ _ Route)as(z&E&Data).
destruct(Yhmj en z tx hp fp sp M P O T A Fit E)as(_&Words).
unfold Yj;rewrite<-(f_equal fst Data:memory z=memory b),Words;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- exact(YfmN _ _ _ _ _ _ Route choice_scoped _(or_introl eq_refl)).
Qed.
End QcF0.
Module QcF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg5 QcX QY QpR QaG QaO Qrj Qv6 Qy8 Qaa QN QlW Qay QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY Qbc QaN QdP Qds Qam QcV.
Import panProps.
Import Ast.
Import Qa0a Q5N QwB QQ QdU QcJ QaY QbIg QbIh QXr Qa7f Qbp Qcf QbIq Qc5 QaB Qa4 Qbf QbIr.
Local Opaque evaluate Yh guestAst Yflg.
Lemma Yhml {F}(s t:state 64 F)tx arr j count lo hi(tab:word 64):mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "arr")arr ->Ya s(strlit "k")(n2w j) ->Ya s(strlit "t")(n2w 4) ->YsT s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(Y7d,s)=(None,t) ->Ya t(strlit "tx")tx/\exists key,Ya t(strlit "w")key/\lo<=w2n key/\w2n key+27<=w2n tab.
Proof.
intros M Tx A K Tag Rows J End Run.
assert(Guard:eval s recipient_guard=Some(ValWord(n2w 1))).
{ change(eval s(Cmp NotLower(loc "t")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)));cbn[eval loc];rewrite Tag;reflexivity. }
unfold Y7d in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
change(evaluate(Yfle true,s)=(None,t))in Run.
destruct(YbEd _ _ _ _ Run)as(vs&pc&ls&sh&val&z&Args&L&Body& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as<-.
split;[apply Yat;[discriminate|exact Tx]|].
unfold lookup_code in L;rewrite(proj1 M),Yacv in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YflS en z arr count lo hi j tab val M ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Rows J End Body)as(key& -> &Range).
exists key;exact(conj(YaS _ _ _)Range).
Qed.
End QcF1.
Module QcF2.
Import Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg5 QcX QY QpR QaG QaO Qrj Qv6 Qy8 Qaa QN QlW Qay QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY Qbc QaN QdP Qds Qam QcV.
Import panProps.
Import Ast.
Import Qa0a Q5N QwB QQ QdU QcJ QaY QbIg QbIh QXr Qa7f Qbp Qcf QbIq Qc5 QaB Qa4 Qbf QbIr QbIu QaXR QmS Qab Qe8 QdJ Qbr QaP Qa3K.
Import alignment.
Local Opaque evaluate Yh guestAst Yflg.
Import QcF1 Qdd.
Local Example returns_tx:YbQC(strlit "tx")Yflg=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhmm {F}(s t:state 64 F):evaluate(Y7d,s)=(None,t) ->exists tag,Ya s(strlit "t")tag.
Proof.
unfold Y7d;rewrite evaluate_eqn;cbn[evaluate_body].
change(recipient_guard)with(Cmp NotLower(loc "t")(panLang.Const(n2w 3))).
cbn[eval loc];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:E;try discriminate.
intros _;exists w;exact E.
Qed.
Theorem Yhmn {F}(b fin:state 64 F)ret tx arr j count lo hi(tab hp fp sp:word 64):mapped b ->evaluate(Seq Y7d(Seq Yflf Yflg),b)=(Some(panSem.Return ret),fin) ->Ya b(strlit "tx")tx ->Ya b(strlit "arr")arr ->Ya b(strlit "k")(n2w j) ->YsT b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->YaK b hp fp sp ->Ybz hp fp sp ->w2n tx+400<=w2n hp ->
(exists tag,Ya b(strlit "t")tag) /\Yj fin tx 0=Yj b tx 0/\
(Ya b(strlit "t")(n2w 4) ->exists key,ret=ValWord tx/\Yj fin tx 152=panSem.Word key/\lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(YaD Y7d _ b fin ret eq_refl Exec)as(c&Read&Rest).
destruct(YaD Yflf _ c fin ret eq_refl Rest)as(after&Put&Tail).
assert(Choice:@Yflv 8 F Y7d).
{ unfold Y7d;apply ProofBatch0087.QbIu.prefix_if;unfold Yfle,YNk;apply ProofBatch0087.QbIu.prefix_framed_call;try lia;[apply YbBQ|apply Ycrd]. }
destruct(Choice b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc&Prev).
assert(T:Ya c(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")Y7d eq_refl _ _ _ Read Logic.I);exact Tx).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact T).
assert(Pa:YaK after hp fp sp)by(unfold YaK;rewrite(proj2(Ybl _ _ _ _ Put));exact Pc).
pose proof(Yflx after fin tx hp fp sp ret(YQ _ _ _ _ Put(YQ _ _ _ _ Read Mb))Ta Al Pa O Fit Tail)as Keep.
assert(F152:w2n(tx+n2w 152)%w=w2n tx+152)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(F0:w2n(tx+n2w 0)%w=w2n tx)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
split;[exact(Yhmm _ _ Read)|split].
- unfold Yj;rewrite Keep by lia.
rewrite(Yr6 c after _ _(tx+n2w 152)%w(w2n tx+8)(YQ _ _ _ _ Read Mb)(Ybe c _ tx(n2w 152)T)ltac:(lia)Put)by lia.
apply Prev;lia.
- intros Tag;destruct(Yhml b c tx arr j count lo hi tab Mb Tx A K Tag Rows J End Read)as(_&key&W&Bounds).
destruct(YbK c after _(loc "w")_ key(Ybe c _ tx(n2w 152)T)W Put)as(_&Cell&_).
exists key;split;[eapply(YbQD _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold Yj;rewrite Keep by lia;exact Cell.
Qed.
End QcF2.
Module QcF3.
Import Qae QbIx QaWI QbIt QbIw Qbc Qdg.
Import alignment.
Import QuT Qbw QaX.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbIr QbIv QbIh QwB.
Local Example read_path:prefix_target Y2c[strlit "tx";strlit "lst"]YJo=Some(Seq Y7d(Seq Yflf Yflg)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark Y2c YJo)=true/\
call_global_check heap_key(enabled YbCy)(before_mark Y2c YJo)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match YJo with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq Y7d(Seq Yflf Yflg).
Local Example arr_path:unique_route(spine_route Y2c after_arr)Y2c after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F)arr count:code s=Yh ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->caller_path Y2c at_recipient t YJo s ->Ya t(strlit "arr")arr.
Proof.
intros C L P;pose proof(Y41 _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route Y2c after_arr)YJo s at_recipient t)in Path.
destruct Path as(q&u& [= <-] &Edge&Tail).
assert(A:Ya u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn[eval]in H;rewrite L in H;injection H as<- end;apply YaS. }
unfold Ya;rewrite(Ymc _ _ _ _(strlit "arr")u t arr_path eq_refl(Yfi _ _ _ _ C Edge)Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F)arr count fields:FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->Ya s(strlit "nfields")fields ->caller_path Y2c at_recipient t YJo s ->count=fields.
Proof.
intros L N P;pose proof(Y41 _ _ _ _ _ P)as Path.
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
Local Lemma materialized_args {F}(en:state 64 F)name body pc params sh(p rem:word 64):FLOOKUP Yh name=Some([(strlit "p",One);(strlit "len",One)],(body,Comb[One;One])) ->lookup_code Yh name[ValWord p;ValWord rem]=Some(pc,(params,sh)) ->Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")rem.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Local Lemma materialized_slices {F}(en mid:state 64 F)args params sh h f sp p rem out:mapped en ->YaK en h f sp ->Ybz h f sp ->w2n p+w2n rem<=w2n h ->args=[ValWord p;ValWord rem] ->lookup_code Yh YbAz args=Some(Yi guestFn_rlp_list_to_slices,(params,sh)) ->evaluate(Yi guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->exists count,out=panSem.RStruct[ValWord h;ValWord count] /\YsT mid h(w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound ->Look Run.
assert(Fn:FLOOKUP Yh YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args(dec_clock en)_ _ _ _ _ p rem Fn Look)as(Par&Length).
exact(Ycnl(set_locals params(dec_clock en))mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(Yfd "tx")[strlit "p";strlit "len"]YyW=Some YbD0.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled YbCy)(before_mark(Yfd "tx")YyW)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcEz QcF0 QcF2.
Theorem Yhmo {F}(s t:state 64 F)ret:mapped s ->Y8 s ->evaluate(YyW,s)=(Some(panSem.Return ret),t) ->exists b pre tx arr count j,reached YyW s YbD1 b/\reached YyW s Y7d pre/\Ya pre(strlit "tx")tx/\
FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\
Ya pre(strlit "arr")arr/\Ya pre(strlit "k")(n2w j) /\3<=j<=5/\j<w2n count/\(forall p len base,Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yo s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx/\w2n tx+400<=w2n arr/\YfmI b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->YsT pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi(tab:word 64),YsT pre arr(w2n count)lo hi ->hi+7<=w2n tab ->exists key,ret=ValWord tx/\Yj t tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab) /\
(Yj t tx 0=Word(n2w 4) ->lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as(First&Second&_&Heap2&_);destruct read_checks as(Third&Heap3).
destruct(YgK _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(YrC _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(Ylt _ _ _ _ R1);apply M|rewrite(YbD _ _ _ _ R1);apply M]).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YzZ _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YQ _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgK _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(Ylt _ _ _ _ Rb);apply M|rewrite(YbD _ _ _ _ Rb);apply M]).
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD2 _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yab tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yh YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBF(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2& (_&_&BelowSlice) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YQ _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(YgK _ _ _ _ read_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbD2 _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yab h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(Ylt _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(YrC _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(YrC _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
 
destruct(Ybb _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yi guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct YfmG as(_b&Fields& ->).
destruct(Fields F first b Logic.I Path2)as(nf&Name&NF).
assert(NF2:Ya second(strlit "nfields")nf)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct YfmF as(_b&Index& ->).
destruct(Index F second pre Logic.I Path3)as(i&Ki&IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _(or_intror(or_introl eq_refl)));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:Ya pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n(proj1 M2));[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+intros src bytes base PS LS Base Pos Bound.
pose proof(YfmN _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "p")(or_introl eq_refl));exact PS).
assert(LF:Ya first(strlit "len")bytes)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(YbD2 _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(YfmR F first b src bytes M1 PF LF Pos Bound Path2)]].
+intros p rem V1 V2 Range;cbn[extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence)Known Slices)as(num&Num&Rows);injection Num as<-.
apply(Yflu second pre tx h(w2n n) (Yab h(n2w(w2n n*16)))f sp' _ _ M2 P2 O2);[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(Yflz pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as(key&Ret&W&Bounds).
pose proof(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold Yj;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(Yhmn pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as((tag&NameTag) &Field&Fixed).
assert(Tsecond:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(Yhmk second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite<-Hp)Path3)as(Header&Local).
assert(TagB:Ya b(strlit "t")tag).
{ unfold Ya in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(Yhmi first b tx tag(proj1 M1)Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold Yj in Is4;rewrite EndMem in Is4.
change(Yj last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite Yq by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(Yj b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' &_&W' &Lower&Upper);rewrite W in W';injection W' as<-;auto.
Qed.
Theorem Yhmp {F}(s t:state 64 F)ret src bytes base:mapped s ->Y8 s ->Ya s(strlit "p")src ->Ya s(strlit "len")bytes ->Yo s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->evaluate(YyW,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord base/\Yj t base 152=panSem.Word key/\
(key=n2w 0 \/w2n src<=w2n key/\w2n key+27<=w2n src+w2n bytes+7) /\
(Yj t base 0=Word(n2w 4) ->w2n src<=w2n key).
Proof.
intros M A P L H Pos Fit Run;destruct(Yhmo s t ret M A Run)as(b&pre&tx&arr&n&j&_&_&_&_&_&_&_&_&Origin&Cells&Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> &Room&flag&data&sz&tail&Top&Lower&End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _(n2w limit)(Cells data sz V1 V2 ltac:(lia))ltac:(rewrite End,Cast;reflexivity||lia))as(key&Ret&W&Bounds&Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag);lia]]];destruct Bounds as[Z|(D&E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
End QcF3.
Module QcF4.
Import Qae QbIx QaWI QbIt QbIw Qbc Qdg.
Import alignment.
Import QuT Qbw QaX.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbIr QbIv QbIh QwB QcF3.
Local Lemma Yhmq {F}(en:state 64 F)name body pc params sh(p len:word 64):FLOOKUP Yh name=Some([(strlit "p",One);(strlit "len",One)],(body,One)) ->lookup_code Yh name[ValWord p;ValWord len]=Some(pc,(params,sh)) ->Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")len.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Lemma Yhmr {F}(s t:state 64 F)len rv:Ya s(strlit "len")len ->evaluate(YyW,s)=(Some(panSem.Return rv),t) ->0<w2n len.
Proof.
intros Len Run;destruct(N.eq_dec(w2n len)0)as[Zero|Pos];[|lia].
assert(Eq:len=n2w 0)by(rewrite<-(n2w_w2n len),Zero;reflexivity);subst len.
lazymatch eval hnf in YyW with Seq ?p ?q=>destruct(Ydv p q s t rv(Qhm.YMo(fun _=>false)(fun _=>False)ltac:(intros;discriminate)p eq_refl)Run)as(u&Guard&_)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Len in Guard.
change(evaluate(Raise(strlit "TxErr")(Const(n2w 1)),s)=(None,u))in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x in Guard end;discriminate.
Qed.
Theorem Yhms {F}(s t:state 64 F)rv p len base:mapped s ->Y8 s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yo s base ->w2n p+w2n len<=w2n base ->evaluate(Ynh,s)=(Some(panSem.Return rv),t) ->exists key,rv=ValWord base/\Yj t base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7) /\
(Yj t base 0=Word(n2w 4) ->w2n p<=w2n key).
Proof.
intros M Aren P Len H Fit Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yh)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yh(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YyW,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(YyW,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn[extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(Yhmq(dec_clock caller)_ _ _ _ _ p len Fn L)as(Pin&Lin).
destruct(Aren)as(hp&fp&sp&Ptr&Ord).
assert(Ain:Y8(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(Yhmp(set_locals ls(dec_clock caller))child _ p len base M Ain Pin Lin H(Yhmr _ _ _ _ Lin Call)Fit Call).
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
Theorem Yhmt {F}(s t:state 64 F)rv p len base:mapped s ->Y8 s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yo s base ->w2n p+w2n len<=w2n base ->evaluate(Ynh,s)=(Some(panSem.Return rv),t) ->exists key,rv=ValWord base/\Yj t base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7).
Proof.
intros M Aren P Len H Fit Run;destruct(Yhms s t rv p len base M Aren P Len H Fit Run)as(key&V&W&B&_);exists key;auto.
Qed.
End QcF4.
Module QcF5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QaV5 QaTi QfW Qg5 Qc5.
Import asm.
Import lemmas.
Definition Yhmu:exp 64:=Op Add[loc "ptxs";scaled_index].
Definition Yhmv:exp 64:=Op Add[loc "ptxs";scaled_index;panLang.Const(n2w 8)].
Lemma Yhmw {F}(s:state 64 F)arr n j pl vs:Ya s(strlit "ptxs")arr ->Ya s(strlit "i")(n2w j) ->j<n ->Y9J s arr n pl ->extra.OPT_MMAP(eval s)decode_args=Some vs ->exists p len,vs=[ValWord p;ValWord len] /\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p&len&P&L&_&Range).
assert(Pa:eval s Yhmu=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(YuA s _ _ arr(n2w j)16 Arr I);unfold Ygr;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s Yhmv=Some(ValWord(YpY arr j))).
{ cbn[Yhmv scaled_index loc eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(YpY arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold YpY;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One Yhmu;panLang.Load One Yhmv]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yhmu))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One Yhmv))as[b|]eqn:B;[|discriminate].
pose proof(YcgE s _ _ _ _ Pa P A)as ->;pose proof(YcgE s _ _ _ _ La L B)as ->;injection Args as<-;exists p,len;auto.
Qed.
End QcF5.
Module QcF6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw QJP.
Theorem Yhmx {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YJZ u ->exists iter ls rv last,reached QG.entry_call start YdB iter/\reached YdB iter YJZ u/\
QJ.entry_call iter(strlit "decode_transaction")decode_args Ynh ls One/\
evaluate(Ynh,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
FLOOKUP(locals u)(strlit "tx")=Some rv/\ globals u=globals last/\memory u=memory last/\memaddrs u=memaddrs last/\
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(YeG _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Yma[seq_second;seq_first]YcqY _ _ _ _ _ YJZ iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ynh,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcF6.
Module QcF7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import Qan QEU QcF4 QJP QcF5 QaV5 QPI QcF6.
Theorem Yhmy {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YJZ u ->
(forall iter,reached QG.entry_call start YdB iter ->reached YdB iter YJZ u ->YyP iter) ->exists iter p len base key,reached YdB iter YJZ u/\reached QG.entry_call start YdB iter/\
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yo iter base/\
Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\
(Yj u base 0=Word(n2w 4) ->w2n p<=w2n key) /\w2n YG<=w2n base/\exists next fp sp,YaK u next fp sp/\Ybz next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(QcF6.Yhmx start u M R)as(iter&ls&rv&last&At&Path&Enter&Run&Tx&G&Mem&Dom&I).
destruct(Bounds iter At Path)as(arr&n&j&pl&base&Arr&Ord&J&Rows&Aren&Hp&Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs&Args&L&Tick);destruct(Yhmw iter arr n j pl vs Arr Ord J Rows Args)as(p&len& -> &End).
assert(Fn:FLOOKUP Yh(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ynh,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(QcF4.Yhmq(dec_clock iter)_ _ _ _ _ p len Fn L)as(P&Len).
assert(Ain:Y8(set_locals ls(dec_clock iter)))by(destruct Aren as(h&f&sp&Gs&Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(Yhms(set_locals ls(dec_clock iter))last rv p len base Mi Ain P Len Hp ltac:(lia)Run)as(key& -> &Cell&Safe&Typed).
destruct Aren as(old&fp&sp&Ptr&OrdA);unfold Yo in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(Rows j J)as(q&bytes&_&_&Low&High).
destruct(Ycrl(set_locals ls(dec_clock iter))last old fp sp _(n2w 0)Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia)Run)as(next&Last&OrdN&Room&_).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold Yj in*;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold Yj;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold YaK;rewrite G;exact Last|auto].
Qed.
Theorem Yhmz {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YJZ u ->
(forall iter,reached QG.entry_call start YdB iter ->reached YdB iter YJZ u ->YyP iter) ->exists iter p len base key,reached YdB iter YJZ u/\reached QG.entry_call start YdB iter/\
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yo iter base/\
Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\
w2n YG<=w2n base/\exists next fp sp,YaK u next fp sp/\Ybz next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Yhmy start u M R Bounds)as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&_&Rest).
exists iter,p,len,base,key;exact(conj Path(conj At(conj Args(conj Hp(conj Tx(conj Cell(conj K Rest))))))).
Qed.
Theorem Yhn0 {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YJZ u ->
(forall iter,reached QG.entry_call start YdB iter ->reached YdB iter YJZ u ->YyP iter) ->exists iter p len base key,reached YdB iter YJZ u/\reached QG.entry_call start YdB iter/\
extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yo iter base/\
Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\
(key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base) /\
w2n YG<=w2n base/\exists next fp sp,YaK u next fp sp/\Ybz next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Yhmz start u M R Bounds)as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&Rest).
exists iter,p,len,base,key;split;[exact Path|split;[exact At|split;[exact Args|split;[exact Hp|split;[exact Tx|split;[exact Cell|]]]]]].
split;[destruct K as[Zero|(Low&High&_)];auto|exact Rest].
Qed.
End QcF7.
Module QcF8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QVE Qc5 QmS Qan Qae QZ.
Definition Yhn1 {F}(s:state 64 F)tx key:=Ya s(strlit "tx")tx/\Yj s tx 152=panSem.Word key/\
(key=n2w 0 \/w2n key+27<=w2n tx) /\w2n YG<=w2n tx/\
exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp/\w2n tx+400<=w2n hp.
End QcF8.
Module QcF9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QVE Qc5.
Lemma Yhn2 {F}(s en:state 64 F)tx:code s=Yh ->Ya s(strlit "tx")tx ->child_run YJZ s Yai en ->Ya en(strlit "tx")tx.
Proof.
intros C Tx Edge;unfold YJZ in Edge;inversion Edge;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_)end.
cbn[extra.OPT_MMAP loc eval]in A;rewrite Tx in A;destruct(FLOOKUP(locals s)(strlit "i"))as[i|]in A;[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yai,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
reflexivity.
Qed.
End QcF9.
Module QcFA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QaV5 QaTi QfW Qg5 Qc5.
Import asm.
Import lemmas.
Import QaM QcF7 QcF5 QPI QVE QcF8 QcF9 Qan.
Lemma Yhn3 {F}(s:state 64 F)p len:YyP s ->extra.OPT_MMAP(eval s)decode_args=Some[ValWord p;ValWord len] ->w2n YG<=w2n p.
Proof.
intros(arr&n&j&pl&base&Arr&I&J&Rows&_)Args.
destruct(Rows j J)as(ptr&size&P&L&Floor&Range).
assert(Pa:eval s Yhmu=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(YuA s _ _ arr(n2w j)16 Arr I);unfold Ygr;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One Yhmu;panLang.Load One Yhmv]=Some[ValWord p;ValWord len])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yhmu))as[a|]eqn:A;[|discriminate].
destruct(eval s(panLang.Load One Yhmv))as[b|];[|discriminate].
rewrite(YcgE s _ _ _ _ Pa P A)in Args;injection Args as ->_;exact Floor.
Qed.
Theorem Yhn4 {F}(start en:state 64 F)lower(floor:N):mapped start ->reached QG.entry_call start Yai en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\forall hp,Yo iter hp ->floor<=w2n hp) ->exists tx key,floor<=w2n tx/\Yhn1 en tx key/\aligned 3 tx/\(key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros M R Cut Bounds;destruct(Ycqf start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(OnPath:forall iter,reached QG.entry_call start YdB iter ->reached YdB iter YJZ u ->YyP iter/\forall hp,Yo iter hp ->floor<=w2n hp).
{ intros iter Site To;apply Bounds;[pose proof(YaE _ _ _ _ To);lia|exact Site]. }
destruct(Yhn0 start u M At(fun iter Site To=>proj1(OnPath iter Site To)))as(iter&p&len&tx&key&To&Site&Args&Hp&Tx&Cell&K&Low&hp&fp&sp&Ptr&Ord&Fit).
destruct(OnPath iter Site To)as(Bd&Size).
pose proof(Yhn3 iter p len Bd Args)as Floor.
assert(Al:aligned 3 tx).
{ destruct Bd as(arr&n&j&pl&base&_&_&_&_& (h&f&sp0&P&O) &_).
unfold Yo in Hp;rewrite(proj1 P)in Hp;injection Hp as<-;exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))). }
exists tx,key;split;[exact(Size tx Hp)|];split;[|split;[exact Al|]];[|destruct K as[Zero|Range];[left;exact Zero|right;lia]].
split;[exact(Yhn2 u en tx(proj1(path_mapped _ _ _ _ M At))Tx Edge)|].
split;[unfold Yj in*;rewrite Mem;exact Cell|split;[destruct K;[now left|right;lia]|split;[exact Low|]]].
exists hp,fp,sp;split;[unfold YaK;rewrite G;exact Ptr|auto].
Qed.
Theorem Yhn5 {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yai en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->Ya en(strlit "tx")tx ->Yj en tx 152=panSem.Word(n2w 0) ->Yj en tx 0<>panSem.Word(n2w 4).
Proof.
intros M R Cut Input Name Zero Is4.
destruct(Ycqf start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(Bounds:forall iter,reached QG.entry_call start YdB iter ->reached YdB iter YJZ u ->YyP iter).
{ intros iter Site To;apply Input;[pose proof(YaE _ _ _ _ To);lia|exact Site]. }
destruct(Yhmy start u M At Bounds)as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&_&Typed&_).
pose proof(Yhn2 u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold Ya in Name,Bound;rewrite Name in Bound;injection Bound as<-.
unfold Yj in Zero,Is4,Cell,Typed;rewrite Mem in Zero,Is4.
rewrite Zero in Cell;injection Cell as<-.
specialize(Typed Is4);pose proof(Yhn3 iter p len(Bounds iter Site To)Args)as Floor.
change(w2n p<=0)in Typed;change(w2n YG)with 2701132496 in Floor;lia.
Qed.
End QcFA.
Module QcFB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca.
Import alignment.
Import QpE Qon Qd7 QaS QcFA QcF8 QPI Qan.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Yga first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis P:YC QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Lemma Yhn6 iter:reached QG.entry_call start YdB iter ->lower<=clock iter ->guard iter.
Proof.
intros At Cut;destruct(Yko _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcqX start head M Loop)as(init&j&R&Hist).
apply(Yexh first bo arr pl rows n bs ws head(dec_clock head)eq_refl).
refine(YehC start lower guard(Yexh first bo arr pl rows n bs ws)_ Body init head j M R Hist _(Seed init R)).
- intros u v rv Site Run T(Mu& [Out Cat] &Word&Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(YekY start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YQ _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+exact(YeaS start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
+intros c C;exact(YeCT start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
- change(lower<=clock head-1)in Cut;lia.
Qed.
Theorem Yhn7 en:reached QG.entry_call start Yai en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->exists tx key,w2n arr+128<=w2n tx/\Yhn1 en tx key/\aligned 3 tx/\
(key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros At Cut Input;apply(Yhn4 start en lower _ M At Cut).
intros iter Time Site;split;[exact(Input iter Time Site)|].
destruct(Yhn6 iter Site Time)as(_& [Out _] &_).
destruct Out as(h&buf&block&tab&_&_&_&_& (_&_& (top&Ptr&Bound) &_) &_).
intros hp H;unfold Yo in H;rewrite Ptr in H;injection H as<-;lia.
Qed.
End Guarded.
End QcFB.
Module QcFC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca.
Import alignment.
Import QpE Qon Qd7 QaS QcFA QcF8 QPI Qan QcFB QpT QSq Qkg Qd9 QqZ QbXA.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Yga first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis P:YC QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
End Guarded.
End QcFC.
Module QcFD.
Import QbX Qab.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QdJ Qa1C Qik Qcf QQJ Qa5n Qdd Qfv QaO.
Import alignment.
Import QaXR QbIr QbIs Qah0 Qe8 QaX Qbw Qkg Qb3E QiF Qoj Qa7i QbIt Qb3D Qdr Qa5m.
Definition Yhn8:=Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]:prog 64.
Definition Yhn9 off k:=Store(increment tx_key(n2w off))(Var Local k):prog 64.
Example clear_to_extent:YPl=Seq Yhn8(Seq(Yhn9 384(strlit "p"))(Seq(Yhn9 392(strlit "len"))Yfls)).
Proof. reflexivity. Qed.
Theorem YhnA {F}(s t:state 64 F)tx hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->evaluate(Yhn8,s)=(None,t) ->globals t=globals s/\locals t=locals s/\YauV t tx 50.
Proof.
intros M A O T Al Fit E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&v&mid&Args&Look&Run&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
destruct(Y48 s mid 400 tx pc ls sh v ltac:(vm_compute;reflexivity)eq_refl(proj1 M)Look Al ltac:(pose proof(w2n_lt hp);lia)Run)as(G&_).
split;[exact G|split;[reflexivity|]].
unfold lookup_code in Look;rewrite(proj1 M),YWO in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
refine(Yaug 400(set_locals(FEMPTY|++ [(strlit "dst",ValWord tx);(strlit "n",ValWord(n2w 400))])(dec_clock s))mid tx v ltac:(vm_compute;reflexivity)eq_refl _ _ Al ltac:(pose proof(w2n_lt hp);lia)Run).
Unshelve. all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord tx) |+ (strlit "n",ValWord(n2w 400)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YhnB {F}(s b:state 64 F)tx hp fp sp ptr len:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "len")len ->caller_path(Yfd "lst")YbD1 b YPl s ->forall off,off=208 \/off=216 ->Yj b tx off=panSem.Word(n2w 0).
Proof.
intros M A O T Al Fit Ptr Len Path off Which;rewrite clear_to_extent in Path.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(u&Clear&Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(v&PutP&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(w&PutN&Tail).
destruct(YhnA s u tx hp fp sp M A O T Al Fit Clear)as(Gu&Lu&Zero).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite Lu;exact T).
assert(Pu:Ya u(strlit "p")ptr)by(unfold Ya;rewrite Lu;exact Ptr).
destruct(YbK u v _(Var Local(strlit "p"))_ ptr(Ybe _ _ _(n2w 384)Tu)Pu PutP)as(_&_&Kp).
destruct(Ybl _ _ _ _ PutP)as(Lv&Gv).
assert(Tv:Ya v tx_key tx)by(unfold Ya;rewrite Lv;exact Tu).
assert(Nv:Ya v(strlit "len")len)by(unfold Ya;rewrite Lv,Lu;exact Len).
destruct(YbK v w _(Var Local(strlit "len"))_ len(Ybe _ _ _(n2w 392)Tv)Nv PutN)as(_&_&Kn).
destruct(Ybl _ _ _ _ PutN)as(Lw&Gw).
assert(Tw:Ya w tx_key tx)by(unfold Ya;rewrite Lw;exact Tv).
assert(Aw:YaK w hp fp sp)by(unfold YaK;rewrite Gw,Gv,Gu;exact A).
assert(Mw:mapped w)by exact(YQ _ _ _ _ PutN(YQ _ _ _ _ PutP(YQ _ _ _ _ Clear M))).
destruct(YfJ _ _ _ _ _ Tail)as(z&Run&Same).
destruct(Yflt w z tx hp fp sp Mw Aw O Tw ltac:(intros x sh Bad;discriminate)Fit Run)as(_&Keep).
assert(Off:w2n(tx+n2w off)%w=w2n tx+off)by(apply Yq;pose proof(w2n_lt hp);lia).
unfold Yj;rewrite<-(f_equal fst Same:memory z=memory b),(Keep(tx+n2w off)%w ltac:(lia)ltac:(lia)),Kn,Kp.
- destruct Which as[->| ->];[exact(Zero 26 ltac:(lia))|exact(Zero 27 ltac:(lia))].
- intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcFD.
Module QcFE.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw Qa0b QwB QaWI Ql3 QaO Qb3D Q2Q.
Example nfields_range:pvrange(strlit "nfields")(Yfd "lst")YPl 0 18446744073709551615=Some(9,14).
Proof. vm_compute;reflexivity. Qed.
Import QcFD.
Theorem YhnC {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaK s hp0 fp0 sp0 ->Ybz hp0 fp0 sp0 ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(YyW,s)=(Some(panSem.Return rv),t) ->exists(second last:state 64 F)tx h cnt fp sp,(forall off,off=208 \/off=216 ->Yj second tx off=panSem.Word(n2w 0)) /\reached YyW s YJo second/\
evaluate(YJo,second)=(Some(panSem.Return rv),last) /\Yy t=Yy last/\mapped second/\
Ya second(strlit "tx")tx/\w2n tx+400<=w2n h/\
FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) /\
YsT second h(w2n cnt)(w2n src)(w2n src+w2n n) /\w2n src+w2n n<=w2n h/\
YaK second(Yab h(n2w(w2n cnt*16)))fp sp/\Ybz(Yab h(n2w(w2n cnt*16)))fp sp/\
w2n h+w2n cnt*16<=w2n(Yab h(n2w(w2n cnt*16))) /\
(forall w,Ya second(strlit "nfields")w ->9<=w2n w<=14).
Proof.
intros M P0 O0 Ps Ls Room E.
assert(Arenas:Y8 s)by(exists hp0,fp0,sp0;split;[exact P0|exact O0]).
assert(Nz:n<>n2w 0).
{ destruct rlp_decoder_shape as(er&ea&shb&eb&Sh);pose proof E as E0;rewrite Sh in E0.
destruct(YMm _ _ _ _ _ _ _ E0)as(G0&_);intro Z;subst n.
cbn[eval]in G0;unfold Ya in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite bool_decide_eq_true_2 in G0 by reflexivity;injection G0 as G0;vm_compute in G0;discriminate G0. }
destruct decoder_prefix_checks as(First&Second&Third&Heap2&Heap3).
destruct(YgK _ _ _ _ tx_alloc_keys _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&Slots1&Bind1).
destruct(YrC _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path1 First M Arenas)as(tx&fp&sp&P&O).
pose proof(YbD2 _ _ _ _ _ Path1(proj1 M)tx_alloc_heap)as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P)as H;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in H;rewrite H0 in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;rewrite(proj1 P0)in H;injection H;auto. }
subst tx.
assert(Ma:mapped a)by(split;[rewrite(Ylt _ _ _ _ R1);apply M|rewrite(YbD _ _ _ _ R1);apply M]).
assert(Pa:Ya a(strlit "p")src)by(unfold Ya;rewrite(Slots1 _(or_introl eq_refl));exact Ps).
assert(La:Ya a(strlit "len")n)by(unfold Ya;rewrite(Slots1 _(or_intror(or_introl eq_refl)));exact Ls).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YzZ _ _ _ _(dec_clock a)allocated hp0 fp sp v(proj1 Ma)P O L Alloc)as(-> &RoomT&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YQ _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")hp0)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(P1p:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa).
assert(L1p:Ya first(strlit "len")n)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La).
destruct(YgK _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Zero:forall off,off=208 \/off=216 ->Yj b hp0 off=panSem.Word(n2w 0)).
{ refine(YhnB first b hp0(Yab hp0(n2w 400))fp sp src n M1 P1 O1 T1(proj1(proj2(proj2(proj2(proj2(proj2 O))))))_ P1p L1p Path2).
exact RoomT. }
assert(Mb:mapped b)by(split;[rewrite(Ylt _ _ _ _ Rb);apply M|rewrite(YbD _ _ _ _ Rb);apply M]).
destruct(YbCc _ _ _ _ _ _(@YbCx F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD2 _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yab hp0(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")hp0)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
pose proof(YfZS(strlit "nfields")_ _ _ _ _ Path2 0 18446744073709551615 9 14 nfields_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as NFb.
 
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
pose proof(YSE _ _ _ _ Q9 slices_marked)as ->.
pose proof(guard_skip _ _ _ _ _ Gd)as ->.
assert(Pu1:Ya u1(strlit "p")src)by(unfold Ya;rewrite(QaO.Ybi _ _ Fp _ _ _ Mz Logic.I);exact P1p).
assert(Lu1:Ya u1(strlit "len")n)by(unfold Ya;rewrite(QaO.Ybi _ _ Fl _ _ _ Mz Logic.I);exact L1p).
destruct(Ybl _ _ _ _ St1)as(K1&_);destruct(Ybl _ _ _ _ St2)as(K2&_).
destruct(Ybl _ _ _ _ St3)as(K3&_).
assert(Mu3:mapped u3)by exact(YQ _ _ _ _ St2(YQ _ _ _ _ St1(YQ _ _ _ _ Mz M1))).
lazymatch type of Disp with evaluate(_,?st)=_=>set(x:=st)in Disp end.
assert(Px:Ya x(strlit "p")src)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Pu1).
assert(Lx:Ya x(strlit "len")n)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Lu1).
destruct(YepI x y src n g1 rest1 g2 er ea Mu3 Px Lx Fr Disp)as(st&rm&tv&Ty&Fs&Cases).
assert(Tb2:FLOOKUP(locals y2)(strlit "top")=Some tv)by(rewrite K3;exact Ty).
pose proof(w2n_lt hp0)as Hfit.
assert(Ends:w2n st+w2n rm=w2n src+w2n n/\w2n src<=w2n st).
{ assert(N1:1<=w2n n)by(destruct(N.eq_dec(w2n n)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n n),Z;reflexivity|lia]).
destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite Yq by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(YaAt st rm tv Fs ltac:(lia))as(flag&ta&tm& -> &Lo&Sum).
 
destruct(Yyx _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
cbn[extra.OPT_MMAP eval]in SliceArgs;rewrite Tb2 in SliceArgs;cbn in SliceArgs;injection SliceArgs as<-.
pose proof Look as Look';change YbAz with(strlit "rlp_list_to_slices")in Look';unfold lookup_code in Look';rewrite(proj1 Mb),slices_lookup in Look'.
destruct(_&&_)%bool in Look';[injection Look' as<- <- <-|discriminate Look'].
lazymatch type of Slices with evaluate(_,?st)=_=>set(c:=st)in Slices end.
assert(Pc:Ya c(strlit "p")ta)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c(strlit "len")tm)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
subst h;change(w2n(n2w 400:word 64))with 400 in RoomT.
destruct(Ycnl c mid _ f sp' ta tm out Mb Pb Ob Pc Lc ltac:(lia)Slices)as(cnt& -> &D).
destruct(YbBF c mid _ f sp' _ Mb Pb Ob Slices)as(cnt' &Eq&_&SliceRoom&P2&O2& (_&_&Old) &_).
injection Eq as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YQ _ c _ _ Slices Mb).
destruct(YrC _ _ _ _ _ Path2 _ _ Bind2)as(ex2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
cbn[extra.OPT_MMAP eval]in A';rewrite Tb2 in A';cbn in A';injection A' as<-.
rewrite(proj1 Mb)in L',Look;rewrite Look in L';injection L' as<- <- <-.
pose proof(eq_trans(eq_sym Call')Slices)as Same;injection Same as -> ->;fold second in End';rewrite Body in End';injection End' as<-.
exists second,z3,hp0,(Yab hp0(n2w 400)),cnt,f,sp';split.
{ intros off Qoff;change(memory mid(hp0+n2w off)%w=panSem.Word(n2w 0)).
rewrite Old;[exact(Zero off Qoff)|rewrite Yq by(pose proof(w2n_lt(Yab hp0(n2w 400)));lia);lia]. }
split;[exact R3|split;[exact Body|split;[exact(eq_trans Mem1 MG2)|split;[exact M2|]]]].
split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|].
split;[lia|split;[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
assert(W1:w2n src<=w2n ta)by lia;assert(W2:w2n ta+w2n tm<=w2n src+w2n n)by lia.
split;[exact(YepJ second _ _ _ _ _ _ D W1 W2)|split;[lia|split;[exact P2|split;[exact O2|split;[exact SliceRoom|]]]]].
intros w W;apply NFb;unfold second,Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact W.
Qed.
End QcFE.
Module QcFF.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g.
Lemma YhnD p i:w2n p+w2n i*24+24<=dimword 64 ->
(Ygr p i 24+n2w 8)%w<>(Ygr p i 24+n2w 0)%w/\(Ygr p i 24+n2w 16)%w<>(Ygr p i 24+n2w 0)%w.
Proof.
intros Room;pose proof(YbBc p i 0 Room ltac:(lia))as A0;pose proof(YbBc p i 8 Room ltac:(lia))as A8;pose proof(YbBc p i 16 Room ltac:(lia))as A16.
split;intro Eq;[rewrite Eq in A8|rewrite Eq in A16];lia.
Qed.
 
Lemma YhnE {F} (s t:state 64 F)p i addr keys count:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->Ya s(strlit "keys")keys ->eval s YVQ=Some(ValWord count) ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YbAX,s)=(None,t) ->memory t(Ygr p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros P I Address Keys Count Room E;destruct(YdV _ _ _ _ _ _ E)as(base&last&A&Rest& ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base)in A;rewrite(YuA _ _ _ _ _ _ P I)in A;injection A as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya3 _ _ _ _ Rest)as(u&First&T);destruct(Ya3 _ _ _ _ T)as(v&Second&Remaining).
destruct(Ya3 _ _ _ _ Remaining)as(z&Third&End).
assert(R:Ya start(strlit "rec")(Ygr p i 24))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya start(strlit "addr")addr)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(Ybl _ _ _ _ First))as Lu;pose proof(proj1(Ybl _ _ _ _ Second))as Lv.
assert(Ru:Ya u(strlit "rec")(Ygr p i 24))by(unfold Ya;rewrite Lu;exact R).
assert(Rv:Ya v(strlit "rec")(Ygr p i 24))by(unfold Ya;rewrite Lv;exact Ru).
assert(K:Ya u(strlit "keys")keys)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v YVQ=Some(ValWord count))by(rewrite(YbAd v s ltac:(rewrite Lv,Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbK _ _ _(loc "addr")_ addr(Ybe _ _ _(n2w 0)R)Addr First)as(_&W0&_).
destruct(YbK _ _ _(loc "keys")_ keys(Ybe _ _ _(n2w 8)Ru)K Second)as(_&_&F8).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _(n2w 16)Rv)Ct Third)as(_&_&F16).
destruct(YcY _ _ _ _ End)as(new&_& ->).
destruct(YhnD p i Room)as(D8&D16).
change(memory z(Ygr p i 24+n2w 0)%w=panSem.Word addr).
rewrite F16 by(intro Eq;apply D16;symmetry;exact Eq);rewrite F8 by(intro Eq;apply D8;symmetry;exact Eq);exact W0.
Qed.
Theorem YhnF {F} (s t:state 64 F)p i addr:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YbAW,s)=(None,t) ->memory t(Ygr p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros M P I Address Room E.
destruct(Yhf _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&Look&Call&Body& ->).
change(OPT_MMAP(eval s)[Panop Mul[YVQ;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args.
destruct(eval s YVQ)as[[[count]| |]|]eqn:Count;try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU child mid _ _(proj1 M)Size Call)as(base&_&_&_& -> &_&_).
rewrite keys_shape in Body;destruct(YdV _ _ _ _ _ _ Body)as(v&u& [= <-] &Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya3 _ _ _ _ Both)as(z&Loop&Finish).
assert(K:Ya start(strlit "keys")base)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start YVQ=Some(ValWord count))by(rewrite(YbAd start s ltac:(unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
assert(Kept:forall k,QaO.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k)by(intros k Ok;exact(QaO.Ybi k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u(Ygr p i 24+n2w 0)%w=panSem.Word addr);apply(YhnE z u p i addr base count);try assumption.
- unfold Ya;rewrite(Kept(strlit "recs")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold Ya;rewrite(Kept(strlit "i")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold Ya;rewrite(Kept(strlit "addr")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold Ya;rewrite(Kept(strlit "keys")eq_refl);exact K.
- rewrite(YbAd z start(Kept YbAU eq_refl));exact Ns.
Qed.
Import Qa0a QwB QaWI QbIg Qau.
Lemma YhnG {F} g eid arg tail(s t:state 64 F):evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(None,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;auto.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
Definition YhnH(off:N):exp 64:=if off=?0 then Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]else Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w off)].
Definition YhnI:list(exp 64):=[panLang.Load One(YhnH 0);panLang.Load One(YhnH 8)].
Example outer_shape:exists sh1 e1 a1 sh2 e2 a2 sh4 sla sh5 soa,YJk=DecCall(strlit "it")sh1(strlit "rlp_item")YhnI(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1 a1)panLang.Skip)
(DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2 a2)panLang.Skip)
(DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)]
(DecCall(strlit "sl")sh4(strlit "tx_list_item")sla(DecCall(strlit "slots")sh5(strlit "rlp_list_to_slices")soa YbAW)))))).
Proof. do 10 eexists;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP Yh(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
 
Theorem YhnJ {F}(s t:state 64 F)hp fp sp p i arr cnt lo hi:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YsT s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YJk,s)=(None,t) ->exists k,memory t(Ygr p i 24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi.
Proof.
intros M Ptr O P I Lst Desc Ic Hi Room E.
destruct outer_shape as(sh1&e1&a1&sh2&e2&a2&sh4&sla&sh5&soa&Shape);rewrite Shape in E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&Look&Call&Body& ->).
destruct(Desc(w2n i)Ic)as(src&bytes& (Ps&Ls) &Low&_&Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(YhnH 0)=Some(ValWord(Yng arr i))).
{ cbn[YhnH N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Yng,Ygr.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(YhnH 8)=Some(ValWord(Yng arr i+n2w 8)%w)).
{ cbn[YhnH N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Yng,Ygr.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold YhnI in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(YhnH 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(YhnH 8)))as[vb|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yg4 _ _ _ R)as(a0& ->);destruct(Yg4 _ _ _ S)as(b0& ->).
pose proof(Yme _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as<-.
pose proof(Yme _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as<-.
rewrite(proj1 M)in Look.
destruct(YaAo src bytes val hi(YaAn src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))as(tag&payload&size&total& -> &Above&_&_&_&Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbBR(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _(n2w 0)ltac:(vm_compute;reflexivity)Look M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YQ _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in Body end.
destruct(YhnG _ _ _ _ _ _ Body)as(_&Body1).
destruct(Yhf _ _ _ _ _ _ _ Body1)as(vs2&pc2&ls2&rt2&val2&z2&u2&Args2&Look2&Call2&Body2& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as<-.
assert(C1:code st1=Yh)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:Ya c2(strlit "p")payload)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:Ya c2(strlit "len")size)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycnl c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2& -> &D2).
pose proof(YQ _ _ _ _ Call2 M1)as M2.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in Body2 end.
destruct(YhnG _ _ _ _ _ _ Body2)as(G2&Body3).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 0 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p0&n0&Dz&L0&_&S0).
destruct(Yhf _ _ _ _ _ _ _ Body3)as(vs3&pc3&ls3&rt3&val3&z3&u3&Args3&Look3&Call3&Body4& ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as<-.
assert(C2:code st2=Yh)by exact(proj1 M2).
unfold lookup_code in Look3;rewrite C2,Yacv in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3 end.
assert(Ar:Ya c3(strlit "arr")n1)by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:Ya c3(strlit "i")(n2w 0))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Wd:Ya c3(strlit "width")(n2w 20))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c3 n1(n2w 0)p0 n0)by exact Dz.
destruct(YflR c3 z3 n1(n2w 0)p0 n0(n2w 20)(w2n payload+w2n size)val3 M2 Ar Ix Wd Dc S0 ltac:(lia)Call3)as(key& -> &K0&K20).
pose proof(YQ _ _ _ _ Call3 M2)as M3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in Body4 end.
destruct(Yhf _ _ _ _ _ _ _ Body4)as(vs4&pc4&ls4&rt4&val4&z4&u4&_&Look4&Call4&Body5& ->).
assert(M4:mapped z4).
{ rewrite(proj1 M3:code st3=Yh)in Look4;unfold lookup_code in Look4;destruct(FLOOKUP Yh _)as[[? [? ?]]|]in Look4;[|discriminate].
destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate];exact(YQ _ _ _ _ Call4 M3). }
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in Body5 end.
destruct(Yhf _ _ _ _ _ _ _ Body5)as(vs5&pc5&ls5&rt5&val5&z5&u5&_&Look5&Call5&Keys& ->).
assert(M5:mapped z5).
{ rewrite(proj1 M4:code st4=Yh)in Look5;unfold lookup_code in Look5;destruct(FLOOKUP Yh _)as[[? [? ?]]|]in Look5;[|discriminate].
destruct(_&&_)%bool in Look5;[injection Look5 as<- _ _|discriminate];exact(YQ _ _ _ _ Call5 M4). }
lazymatch type of Keys with evaluate(_,?st)=_=>set(st5:=st)in Keys end.
assert(P5:Ya st5(strlit "recs")p)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(I5:Ya st5(strlit "i")i)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
assert(A5:Ya st5(strlit "addr")key)by(unfold st5,st4,st3,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YhnF st5 u5 p i key M5 P5 I5 A5 Room Keys)as Wk.
change(w2n(n2w 20:word 64))with 20 in K20;exists key;split;[exact Wk|split;lia].
Qed.
End QcFF.
Module QcFG.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g Qa0a QwB QaWI QbIg Qau QcFF.
Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:YsT s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->YsT t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(YzD arr j 8)as(A0&A8).
assert(W0:w2n(Yng arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yq;lia).
assert(W8:w2n(Yng arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yq;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.
Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(Ygr p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbBc p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.
Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YaK s hp fp sp ->Ybz hp fp sp ->YsT s arr(w2n cnt)lo hi ->hi<=w2n hp ->w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=Yjt 16 ->w2n p+limit*24<=w2n hp ->w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(Ygr p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(Ygr p(n2w j)24+n2w 0)%w=memory s(Ygr p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:Yjt 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(YhnJ(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbBa(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybi(strlit "recs")YJk eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))by(rewrite(QaO.Ybi(strlit "lst")YJk eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(YhO(strlit "i")YJk 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(Ygr p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbBc p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:YsT u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbBU(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YQ _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbBU(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.
Import QbWw Qa7e Qhi Qgy Q4d QfN QVZ QRN Qay QJO QrU QbB.
 
Theorem YhnK {F} (s t:state 64 F)ret hp fp sp src len:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "p")src ->Ya s(strlit "len")len ->w2n src+w2n len<=w2n hp ->evaluate(YbB3,s)=(Some(panSem.Return ret),t) ->exists p count,ret=panSem.RStruct[ValWord p;ValWord count] /\
YgQ2 t p(w2n count)(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n len).
Proof.
intros M P0 O0 Ps Ls Lim E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yh YbAz=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-.
pose proof L as L';unfold lookup_code in L';rewrite(proj1 M),slices_lookup in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call end.
assert(Pc:Ya c0(strlit "p")src)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycnl c0 mid hp fp sp src len slices M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
destruct(YbBF c0 mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&SlicesLow) &_).
injection Sl as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(extra.OPT_MMAP(eval bound)[Panop Mul[YE3;panLang.Const(n2w 24)]]=Some args)in Args;cbn[extra.OPT_MMAP eval]in Args;destruct(eval bound YE3)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YE3=Some(ValWord n))by(unfold bound,YE3;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yab hp(n2w(w2n count*16)))in*.
destruct(YzZ _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq access_loop Y5j,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMh F(fun _=>False)access_loop)by(intros st fin val Q;exact(Yun access_loop eq_refl _ _ _ Q)).
destruct(Ydv access_loop Y5j entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Lst:FLOOKUP(locals entry)(strlit "lst")=Some(panSem.RStruct[ValWord hp;ValWord count]))by(unfold entry,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(Yab p(count*n2w 24)%w))by(split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound)by exact(YQ _ c0 _ _ Call M).
assert(Map:mapped entry)by exact(YQ _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YE3=Some(ValWord count))by(unfold YE3 in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(YbB2 entry finish _ _ _ Map P I Hp count Ne(N.le_0_l _)Loop)as(ws&q&Rows&_&_&Length).
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
assert(De:YsT entry hp(w2n count)(w2n src)(w2n src+w2n len)).
{ unfold YsT,descriptor in*;change(memory entry)with(memory allocated);rewrite AllocMem;exact D0. }
pose proof(w2n_lt(Yab p(count*n2w 24)%w))as Fit.
destruct(decoded_rows_keys _ _ _ _ _ Rows _ _ _ hp count(w2n src)(w2n src+w2n len)(w2n count)Map P I Lst Ptr Ok De ltac:(lia)ltac:(rewrite Length;cbn;lia)ltac:(lia)Bnd ltac:(lia)ltac:(lia))as(Keys&_).
assert(Mem:Yy end_=Yy finish).
{ rewrite evaluate_eqn in Done;cbn[Y5j evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
pose proof(Yt3 _ _ _ _ Done)as V.
assert(Pf:Ya finish(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybi(strlit "recs")access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YE3=Some(ValWord count)).
{ unfold YE3 in*;cbn[eval]in Cnt|- *;rewrite(QaO.Ybi(strlit "lst")access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
cbn[Y5j eval extra.OPT_MMAP]in V;fold(eval finish YE3)in V;rewrite Pf,Nf in V;injection V as<-.
exists p,count;split;[reflexivity|].
change(w2n(n2w 0:word 64))with 0 in Keys,Length.
intros j J;destruct(Keys j ltac:(lia)ltac:(lia))as(k&W&K).
exists k;split;[|exact K].
change(memory end_(Ygr p(n2w j)24)=panSem.Word k);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite<-(proj1 WORD_ADD_0(Ygr p(n2w j)24));exact W.
Qed.
End QcFG.
Module QcFH.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Q7M QmS Qa7g Qa0a QwB QaWI QbIg Qau QcFF.
Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:YsT s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->YsT t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(YzD arr j 8)as(A0&A8).
assert(W0:w2n(Yng arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yq;lia).
assert(W8:w2n(Yng arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yq;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.
Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(Ygr p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbBc p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.
Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YaK s hp fp sp ->Ybz hp fp sp ->YsT s arr(w2n cnt)lo hi ->hi<=w2n hp ->w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=Yjt 16 ->w2n p+limit*24<=w2n hp ->w2n arr+w2n cnt*16<=w2n p ->
(forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(Ygr p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\
(forall j,j<w2n i ->memory t(Ygr p(n2w j)24+n2w 0)%w=memory s(Ygr p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:Yjt 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(YhnJ(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbBa(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybi(strlit "recs")YJk eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))by(rewrite(QaO.Ybi(strlit "lst")YJk eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(YhO(strlit "i")YJk 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(Ygr p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbBc p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:YsT u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbBU(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YQ _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbBU(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.
Import QbWw Qa7e Qhi Qgy Q4d QfN QVZ QRN Qay QJO QrU QbB QcFG QbIg Q7X QbX5.
 
Lemma YhnL {F}(s t:state 64 F)arr idx p n hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yi guestFn_tx_list_item,s)=(Some(panSem.Return ret),t) ->exists a m,ret=panSem.RStruct[ValWord a;ValWord m] /\w2n p<=w2n a/\w2n a+w2n m<=hi.
Proof.
intros M A I(P&N)Fit High Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One YflP]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One YflP))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(Yg4 _ _ _ R)as(a& ->);destruct(Yg4 _ _ _ S)as(b& ->).
pose proof(Yme _ _ _ _(YuA s _ _ _ _ 16 A I)R)as W;change(memory s(Yng arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(Yme _ _ _ _(YflQ s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAo p n val hi(YaAn p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YMm _ _ _ _ _ _ _ Body)as(_&Done).
lazymatch type of Done with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yt3 _ _ _ _ Done)as V;cbn[eval extra.OPT_MMAP]in V;rewrite It in V;cbn in V;injection V as<-.
exists addr,size;split;[reflexivity|split;lia].
Qed.
Lemma YhnM:FLOOKUP Yh(strlit "tx_list_item")=Some([(strlit "arr",One);(strlit "i",One)],(Yi guestFn_tx_list_item,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YhnN:FLOOKUP Yh(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbB3,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
 
Theorem YhnO {F}(s t:state 64 F)hp fp sp tx arr kk cnt lo hi:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->Ya s(strlit "arr")arr ->Ya s(strlit "k")kk ->YsT s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->evaluate(YbCA,s)=(None,t) ->exists p count,Yj t tx 208=panSem.Word p/\Yj t tx 216=panSem.Word count/\
YgQ2 t p(w2n count)(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M Ptr O Tx Before A K Desc Kc Hi E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&Args&L&Call&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,K;rewrite A,K in Args;injection Args as<-.
rewrite(proj1 M)in L;pose proof L as L';unfold lookup_code in L';rewrite YhnM in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call end.
assert(Ac:Ya c1(strlit "arr")arr)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:Ya c1(strlit "i")kk)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Desc(w2n kk)Kc)as(p0&n0&Dd&L0&_&S0);rewrite n2w_w2n in Dd.
destruct(YhnL c1 mid arr kk p0 n0 hi ret M Ac Ic Dd S0 ltac:(lia)Call)as(a&m& -> &Pa&Am).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbBR(strlit "tx_list_item")_ _ _ _ c1 mid _(n2w 0)ltac:(vm_compute;reflexivity)L M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YQ _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in Body end.
destruct(Yhf _ _ _ _ _ _ _ Body)as(vs2&pc2&ls2&sh2&ret2&mid2&last2&Args2&L2&Call2&Body2& ->).
assert(Al:FLOOKUP(locals bound)(strlit "al")=Some(panSem.RStruct[ValWord a;ValWord m]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Al in Args2;cbn in Args2;injection Args2 as<-.
rewrite(proj1 M1:code bound=Yh)in L2;pose proof L2 as L2';unfold lookup_code in L2';rewrite YhnN in L2';destruct(_&&_)%bool in L2';[injection L2' as<- <- <-|discriminate L2'].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pc:Ya c2(strlit "p")a)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c2(strlit "len")m)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YhnK c2 mid2 ret2 n1 fp sp a m M1 P1 O1 Pc Lc ltac:(lia)Call2)as(p&count& -> &Keys).
destruct(YbBs c2 mid2 _ n1 fp sp M1 P1 O1 Call2)as(p' &count' &ws&Eq&_&_&_& (next&_&_& (Hp1&_) &Rows)).
injection Eq as<- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(bound2:=st)in Body2 end.
assert(Tb:Ya bound2(strlit "tx")tx)by(unfold bound2,bound,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound2)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]))by(unfold bound2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCD bound2 last2 tx p count Tb Pair Body2)as(Base&Count&_&Clean).
exists p,count;split;[exact Base|split;[exact Count|]].
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|lia].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Rows _ Jw)as(Rl&Rh).
pose proof(YgQX p(n2w j)ltac:(pose proof(proj1 O1)as H;unfold sourceBase in H;lia))as RS.
assert(T208:w2n(tx+n2w 208)%w=w2n tx+208)by(apply Yq;lia).
assert(T216:w2n(tx+n2w 216)%w=w2n tx+216)by(apply Yq;lia).
change(memory last2(Ygr p(n2w j)24)=panSem.Word k).
rewrite Clean;[exact W|intro X;rewrite X in RS;lia|intro X;rewrite X in RS;lia].
Qed.
End QcFH.
Module QcFI.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 Qad Qaw QcV Qg2 Qa2 QbH Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Q7X.
Import Qa3B QdI QgA Qpm Qbb Qg5 ProtectedGlobal QaO QU QdP.
Import QaXM Q6m Qa7i QbX QaXO QaXN QaXP QbWw QbX6 QcFH QbX5 QwB.
 
Lemma YhnP {F}(post last:state 64 F)ret tx tag next fp sp cell:mapped post ->Ya post(strlit "tx")tx ->Ya post(strlit "t")tag ->YaK post next fp sp ->Ybz next fp sp ->w2n cell+8<=w2n next ->(forall d,224<=d<384 ->cell<>(tx+n2w d)%w) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->memory last cell=memory post cell.
Proof.
intros M Tx Tag Ptr O Low Out Run.
rewrite following_access in Run;destruct(YaD YOu _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YOu eq_refl _ _ _ Blob Logic.I);exact Tx).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybi(strlit "t")YOu eq_refl _ _ _ Blob Logic.I);exact Tag).
assert(Kb:exists q,YaK b q fp sp/\Ybz q fp sp/\w2n next<=w2n q/\memory b cell=memory post cell).
{ destruct(classical_dec(tag=n2w 3))as[->|Other].
- exact(YcrQ post b cell tx M Tx Tag ltac:(intros d D;apply Out;lia)Blob next fp sp Ptr O Low).
- assert(SkipB:evaluate(YOu,post)=(None,post))by(apply(YcrN post tag(n2w 3));assumption);rewrite SkipB in Blob;injection Blob as<-.
exists next;split;[exact Ptr|split;[exact O|split;[lia|reflexivity]]]. }
destruct Kb as(q&Q&Oq&Gq&Mb).
pose proof(YQ _ _ _ _ Blob M)as Mb'.
destruct(YaD YVX _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YVX eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mz:memory z cell=memory b cell).
{ destruct(classical_dec(tag=n2w 4))as[->|Other].
- destruct(YbCW b z cell tx Mb' Tb Tagb ltac:(apply Out;lia)ltac:(apply Out;lia)Auth q fp sp Q Oq ltac:(lia))as(_&_&_&_&E);exact E.
- assert(SkipA:evaluate(YVX,b)=(None,b))by(apply(YcrN b tag(n2w 4));assumption);rewrite SkipA in Auth;injection Auth as<-;reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb'))as Cz.
destruct(YbC5 z last tx ret cell ltac:(intros d D;apply Out;lia)Cz Tz Done)as(_&Ml).
rewrite Ml,Mz,Mb;reflexivity.
Qed.
 
Theorem YhnQ {F}(pre post last:state 64 F)ret hp fp sp tx tag arr kk cnt lo hi:mapped pre ->YaK pre hp fp sp ->Ybz hp fp sp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->Ya pre(strlit "arr")arr ->Ya pre(strlit "k")kk ->YsT pre arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->evaluate(YDz,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->ret=ValWord tx/\YgQZ last tx(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M P O Tx Tag Typed Size A K Desc Kc Hi Arm Run.
destruct(YcrU pre post last ret hp fp sp tx tag M P O Tx Tag Typed Size Arm Run)as(Val&Widths).
split;[exact Val|split;[exact Widths|]].
pose proof(YcrM _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm)as Table.
pose proof Arm as Arm';unfold YDz in Arm';rewrite evaluate_eqn in Arm';cbn[evaluate_body eval]in Arm';rewrite Tag in Arm'.
cbn[ValWord asm.word_cmp]in Arm';rewrite(bool_decide_eq_false_2 _ Typed)in Arm'.
change(evaluate(YbCA,pre)=(None,post))in Arm'.
destruct(YhnO pre post hp fp sp tx arr kk cnt lo hi M P O Tx Size A K Desc Kc Hi Arm')as(p&count&B&C&Keys).
destruct Table as(p0&n0&ws0&B0&N0&_&_&_& (next&Ptr&Ord& (Start&Pn) &Region)).
rewrite B in B0;injection B0 as<-;rewrite C in N0;injection N0 as<-.
pose proof(YQ _ _ _ _ Arm M)as Mp.
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YDz eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybi(strlit "t")YDz eq_refl _ _ _ Arm Logic.I);exact Tag).
pose proof(w2n_lt next)as Nfit;pose proof(w2n_lt hp)as Hfit.
assert(Keep:forall cell,w2n tx+384<=w2n cell ->w2n cell+8<=w2n next ->memory last cell=memory post cell).
{ intros cell L1 L2;apply(YhnP post last ret tx tag next fp sp cell Mp Tp Tagp Ptr Ord L2);[|exact Run].
intros d D Eq;rewrite Eq in L1;rewrite Yq in L1 by lia;lia. }
assert(Hd:forall d,d=208 \/d=216 ->Yj last tx d=Yj post tx d).
{ intros d D;unfold Yj;assert(Dd:d<224)by lia.
apply(YhnP post last ret tx tag next fp sp _ Mp Tp Tagp Ptr Ord);[rewrite Yq by lia;lia| |exact Run].
intros d' D' Eq;assert(X:w2n(tx+n2w d)%w=w2n(tx+n2w d')%w)by(rewrite Eq;reflexivity).
rewrite !Yq in X by lia;lia. }
intros p' n' Bp Bn;rewrite Hd in Bp,Bn by auto;rewrite B in Bp;injection Bp as<-;rewrite C in Bn;injection Bn as<-.
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|exact Kb].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Region _ Jw)as(Rl&Rh).
pose proof(YgQX p(n2w j)ltac:(pose proof(proj1 O)as H;unfold sourceBase in H;lia))as RS.
rewrite Keep by lia;exact W.
Qed.
End QcFI.
Module QcFJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 Qad Qaw QcV Qg2 Qa2 QbH Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Q7X.
Import Qa3B QdI QgA Qpm Qbb Qg5 ProtectedGlobal QaO QU QdP.
Import QaXM Q6m Qa7i QbX QaXO QaXN QaXP Qmw QaXQ.
Import QbX6 QPL Qml QaX QkR QpH QqZ QwB.
Local Opaque Yh.
Import QbWw QaXM.
Theorem YhnR {F}(pre post last:state 64 F)rv tx hp fp sp(P:word 64->Prop):mapped pre ->YaK pre hp fp sp ->Ybz hp fp sp ->w2n tx+400<=w2n hp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")(n2w 0) ->Yj pre tx 208=panSem.Word(n2w 0) ->Yj pre tx 216=panSem.Word(n2w 0) ->evaluate(YDz,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return rv),last) ->rv=ValWord tx/\YgQZ last tx P.
Proof.
intros M A O Room Tx Tag Base Count Arm Run.
assert(Skip:evaluate(YDz,pre)=(None,pre)).
{ unfold YDz;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Tag.
change(evaluate(panLang.Skip,pre)=(None,pre));rewrite evaluate_eqn;reflexivity. }
rewrite Skip in Arm;injection Arm as<-;rewrite following_access in Run.
destruct(YaD YOu _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(S3:evaluate(YOu,pre)=(None,pre))by(apply(YcrN pre(n2w 0)(n2w 3));[exact Tag|discriminate]);rewrite S3 in Blob;injection Blob as<-.
destruct(YaD YVX _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(S4:evaluate(YVX,pre)=(None,pre))by(apply(YcrN pre(n2w 0)(n2w 4));[exact Tag|discriminate]);rewrite S4 in Auth;injection Auth as<-.
assert(Keep:forall k,k<288 ->rv=ValWord tx/\Yj last tx k=Yj pre tx k).
{ intros k K;refine(YbC5 pre last tx rv(tx+n2w k)%w _(proj1 M)Tx Done).
Unshelve. intros d D E;apply(proj1(Yds tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in E;lia. }
destruct(Keep 208 ltac:(lia))as(R&B);destruct(Keep 216 ltac:(lia))as(_&Nn);rewrite Base in B;rewrite Count in Nn.
split;[exact R|split].
- exists(n2w 0),(n2w 0),[];split;[exact B|split;[exact Nn|split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|]]]]].
split;[|intros j J;change(w2n j<0)in J;lia].
exists hp,fp,sp;split;[unfold YaK;rewrite(YbCZ _ _ _ _(proj1 M)Tx Done);exact A|].
split;[exact O|split;[exact Room|intros j J;change(w2n j<0)in J;lia]].
- intros p n _ C;rewrite Nn in C;injection C as<-;intros j J;change(j<0)in J;lia.
Qed.
End QcFJ.
Module QcFK.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw Qa0b QwB QaWI Ql3 QaO Qb3D Q2Q QcFE Qb3E QcFG QcFI QbX6 QcFH QoZ Qcf QaXN QaXP QaXQ.
Example after_slices_shape:exists sh er ea rest2,YJo=Dec(strlit "arr")sh(RField 0(Var Local(strlit "lst")))
(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2) /\
spine_framed(strlit "arr")YbCB(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2)=true.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example k_range:pvrange(strlit "k")YbCB YJo 0 18446744073709551615=Some(6,8).
Proof. vm_compute;reflexivity. Qed.
Example after_slices_keys:prefix_target YbCB[strlit "tx"]YJo=Some(Seq YDz after_access).
Proof. reflexivity. Qed.
Example decoder_small:decls_good small YyW=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhnS {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst;reflexivity.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
 
Lemma YhnT {F}(pre post:state 64 F)tag:mapped pre ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->evaluate(YDz,pre)=(None,post) ->exists kk,Ya pre(strlit "k")kk.
Proof.
intros M Tag Nz Arm;unfold YDz in Arm;rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Tag in Arm.
cbn[ValWord asm.word_cmp]in Arm;rewrite(bool_decide_eq_false_2 _ Nz)in Arm.
change(evaluate(YbCA,pre)=(None,post))in Arm.
destruct(Yhf _ _ _ _ _ _ _ Arm)as(vs&pc&ls&sh&ret&mid&last&Args&L&_).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals pre)(strlit "arr"))as[va|];[|discriminate Args].
destruct(FLOOKUP(locals pre)(strlit "k"))as[vk|]eqn:K;[|discriminate Args];injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),YhnM in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B.
inversion B as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? Sk _];subst.
cbn in Sk;destruct(Yfh vk(eq_sym Sk))as(kk& ->);exists kk;exact K.
Qed.
 
Import QcFJ QbIt.
Theorem YhnU {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaK s hp0 fp0 sp0 ->Ybz hp0 fp0 sp0 ->Ysd small s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(YyW,s)=(Some(panSem.Return rv),t) ->exists(pre post last:state 64 F)tx hp fp sp,(forall off,off=208 \/off=216 ->Yj pre tx off=panSem.Word(n2w 0)) /\reached YyW s YDz pre/\mapped pre/\
Ya pre(strlit "tx")tx/\YaK pre hp fp sp/\Ybz hp fp sp/\w2n tx+400<=w2n hp/\
evaluate(YDz,pre)=(None,post) /\evaluate(after_access,post)=(Some(panSem.Return rv),last) /\
Yy t=Yy last/\
exists arr(cnt:word 64),Ya pre(strlit "arr")arr/\YsT pre arr(w2n cnt)(w2n src)(w2n src+w2n n) /\
w2n src+w2n n<=w2n hp/\9<=w2n cnt/\(forall kk,Ya pre(strlit "k")kk ->w2n kk<w2n cnt).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(YhnC s t rv hp0 fp0 sp0 src n M P0 O0 Ps Ls Room E)as(second&last&tx&h&cnt&fp&sp&Zero&R3&Body&Mem&M2&Tx&TxRoom&Lst&D&SrcH&P2&O2&SliceRoom&NF).
set(hp:=Yab h(n2w(w2n cnt*16)))in*.
pose proof(w2n_lt hp)as Hfit.
destruct(YgK _ _ _ _ after_slices_keys _ _ _ _ _ R3 Body)as(pre&last' &Path3&R&Slots3&End).
destruct(YcM6 small YepK YyW s YJo second(proj1 M)decoder_small W0 R3)as(W2&_).
destruct(YfJ _ _ _ _ _ Path3)as(z&Run&Same).
destruct(Yepa second z tx hp fp sp M2 W2 P2 O2 Tx ltac:(lia)Run)as(Pz&Keep).
assert(Pp:YaK pre hp fp sp)by(unfold YaK in*;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory second a)by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Mp:mapped pre)by(split;[rewrite(Ylt _ _ _ _ R);apply M|rewrite(YbD _ _ _ _ R);apply M]).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));exact Tx).
 
destruct after_slices_shape as(sh&er&ea&rest2&Sh&Fa).
pose proof Path3 as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va&Eva&Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as<-.
pose proof(YfZT _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:Ya pre(strlit "arr")h)by(unfold Ya;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2&G&_).
pose proof(YhnS _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0.
destruct(FLOOKUP(locals second)(strlit "nfields"))as[[[nf]| |]|]eqn:Nf in G0;try discriminate G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf).
{ destruct(decide(cnt=nf))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf;pose proof(NF cnt Nf)as Cr.
pose proof(YfZS(strlit "k")_ _ _ _ _ Path3 0 18446744073709551615 6 8 k_range
ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as Kr.
 
assert(Dp:YsT pre h(w2n cnt)(w2n src)(w2n src+w2n n)).
{ apply(descriptors_frame second pre h(w2n cnt)_ _ D ltac:(lia)).
intros a A1 A2;apply Kp;lia. }
destruct(YrC _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
destruct(YaD YDz after_access pre last' rv eq_refl End)as(post&Arm&Rest).
exists pre,post,last',tx,hp,fp,sp;split.
{ intros off Qoff;unfold Yj;rewrite<-(f_equal fst Same:memory z=memory pre).
destruct(Yflr second z tx hp fp sp M2 P2 O2 Tx ltac:(intros xx shape0 Bad;discriminate)ltac:(lia)Run)as(_&W).
rewrite(W(tx+n2w off)%w);[exact(Zero off Qoff)| |];rewrite Yq by lia;lia. }
split;[eapply reached_child;[exact R|apply seq_left_run]|].
split;[exact Mp|split;[exact Tp|split;[exact Pp|split;[exact O2|split;[lia|split;[exact Arm|split;[exact Rest|split;[exact(eq_trans Mem MG3)|]]]]]]]].
exists h,cnt;split;[exact Arr|split;[exact Dp|split;[lia|split;[lia|]]]].
intros kk K;pose proof(Kr kk K);lia.
Qed.
 
Theorem YhnV {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaK s hp0 fp0 sp0 ->Ybz hp0 fp0 sp0 ->Ysd small s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(YyW,s)=(Some(panSem.Return rv),t) ->exists tx,rv=ValWord tx/\YgQZ t tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(YhnU s t rv hp0 fp0 sp0 src n M P0 O0 W0 Ps Ls Room E)as(pre&post&last&tx&hp&fp&sp&Zero&R&Mp&Tx&P&O&Before&Arm&Tail&Mem&arr&cnt&Ar&D&Hi&_&Kc).
destruct(YcrV _ _ Arm)as(tag&Tag);exists tx.
assert(K:rv=ValWord tx/\YgQZ last tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n)).
{ destruct(classical_dec(tag=n2w 0))as[->|Nonzero].
- exact(YhnR pre post last rv tx hp fp sp _ Mp P O Before Tx Tag(Zero 208(or_introl eq_refl))(Zero 216(or_intror eq_refl))Arm Tail).
- destruct(YhnT pre post tag Mp Tag Nonzero Arm)as(kk&Id).
exact(YhnQ pre post last rv hp fp sp tx tag arr kk(w2n cnt)(w2n src)(w2n src+w2n n)Mp P O Tx Tag Nonzero Before Ar Id D(Kc kk Id)Hi Arm Tail). }
split;[exact(proj1 K)|exact(YgQb _ _ _ _ Mem(proj2 K))].
Qed.
End QcFK.
Module QcFL.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw Qa0b QwB QaWI Ql3 QaO Qb3D Q2Q QcFE Qb3E QcFG QcFI QbX6 QcFH QoZ Qcf QaXN QaXP QaXQ QcFK QbW.
 
Theorem YhnW {F}(s t:state 64 F)rv src n:mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->evaluate(Ynh,s)=(Some(panSem.Return rv),t) ->exists(entry finish:state 64 F),evaluate(YyW,entry)=(Some(panSem.Return rv),finish) /\
mapped entry/\Yy entry=Yy s/\Yy t=Yy finish/\
Ya entry(strlit "p")src/\Ya entry(strlit "len")n/\Ysd small entry.
Proof.
intros M Ps Ls Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(tx0&u&_&R& ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(rc&z&_&T& ->).
lazymatch type of T with evaluate(_,?st)=_=>set(caller:=st)in*end.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite fix_clock_evaluate in T.
rewrite(evaluate_eqn(panLang.Call _ _ _))in T;cbn[evaluate_body]in T.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate T].
assert(C:code caller=Yh)by apply M.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate T].
destruct(clock caller=?0);[discriminate T|];rewrite fix_clock_evaluate in T.
assert(Fn:FLOOKUP Yh(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YyW,One)))by(vm_compute;reflexivity).
pose proof L as L';unfold lookup_code in L';rewrite C,Fn in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
pose proof(YcM3 small YepK caller _ _ _ _ _ C L)as(Gl&_).
assert(Av:vs=[ValWord src;ValWord n]).
{ cbn[OPT_MMAP eval]in Args;unfold caller,Ya in*;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Ps,Ls in Args;injection Args as<-;reflexivity. }
subst vs.
destruct(evaluate(YyW,set_locals _(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
eexists _,child;split;[exact Call|split;[exact M|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Gl].
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
 
 
End QcFL.
Module QcFM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QaV5 QaTi QfW Qg5 Qc5.
Import asm.
Import lemmas.
Import QaM QcF7 QcF5 QVE QcF8 QcF9 Qan.
Import QcFA QcF6 QcF4 QcFL QcFK QbX6 QbWw QPI Qah QmS QoY Qca QEU Qbg.
Theorem YhnX {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yai en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->Ya en(strlit "tx")tx ->
(exists iter,reached QG.entry_call start YdB iter/\lower<=clock iter/\
forall bo arr pl rows n bs c,YbR iter bo arr pl rows n bs c ->Yuq en bs(YekW tx)) /\
YgQZ en tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx).
Proof.
intros M R Cut Input Name.
destruct(Ycqf start en M R)as(u&At&Edge&G&Mem&Dom&I).
destruct(Yhmx start u M At)as(iter&ls&rv&last&Site&Path&Enter&Run&Tx&Gu&Mu&_).
assert(Time:lower<=clock iter)by(pose proof(YaE _ _ _ _ Path);pose proof(YAr _ _ _ _ Edge);lia).
pose proof(Input iter Time Site)as Bd;pose proof Bd as(arr&n&j&pl&hp&Arr&Id&J&Rows& (old&fp&sp&Ap&O) &H&Fit).
pose proof(proj1 Ap)as Hp;unfold Yo in H;rewrite Hp in H;injection H as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mi.
destruct Enter as(vs&Args&Look&Tick);destruct(Yhmw iter arr n j pl vs Arr Id J Rows Args)as(src&len& -> &End).
pose proof(Yhn3 iter src len Bd Args)as Floor.
assert(Fn:FLOOKUP Yh(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ynh,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in Look.
destruct(QcF4.Yhmq(dec_clock iter)_ _ _ _ _ src len Fn Look)as(Ps&Ls).
destruct(YhnW(set_locals ls(dec_clock iter))last rv src len Mi Ps Ls Run)as(rlp&finish&Dec&Mr&MG0&MG1&P&L&Good).
assert(A:YaK rlp old fp sp)by(unfold YaK;rewrite(f_equal snd MG0:globals rlp=globals iter);exact Ap).
destruct(YhnV rlp finish rv old fp sp src len Mr A O Good P L ltac:(lia)Dec)as(out& -> &K).
pose proof(Yhn2 u en out(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Etx.
unfold Ya in Name,Etx;rewrite Etx in Name;injection Name as<-.
assert(EndMG:Yy en=Yy last)by(unfold Yy;rewrite G,Mem,Gu,Mu;reflexivity).
destruct(YgQb finish en out _(eq_trans EndMG MG1)K)as(Widths&Keys).
assert(Ar:Y8(set_locals ls(dec_clock iter)))by(exists old,fp,sp;exact(conj Ap O)).
destruct(Yhmt(set_locals ls(dec_clock iter))last(ValWord out)src len old Mi Ar Ps Ls(proj1 Ap)ltac:(lia)Run)as(_&Eq&_);injection Eq as ->.
split.
{ exists iter;split;[exact Site|split;[exact Time|]];intros bo array payload rows count bs c Catalog.
apply(YekX iter en bs payload rows count bo array c old Catalog(proj1 Ap)).
- rewrite(proj2(path_mapped _ _ _ _ M R)),(proj2 Mi);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros a Lo Hi;rewrite Mem,Mu.
destruct(Ycrl(set_locals ls(dec_clock iter))last old fp sp(ValWord old)a Mi Ap O Hi Run)as(next&_&_&_&Keep);exact Keep. }
split;[exact Widths|intros p count Pn Cn i Bound].
destruct(Keys p count Pn Cn i Bound)as(key&Word&Bnd);exists key;split;[exact Word|split;lia].
Qed.
End QcFM.
Module QcFN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QaV5 QaTi QfW Qg5 Qc5.
Import asm.
Import lemmas.
Import QaM QcF7 QcF5 QVE QcF8 QcF9 Qan.
Import QcFA QcF6 QcF4 QcFL QcFK QbX6 QbWw QPI Qah QmS QoY Qca QEU Qbg QcFM.
Theorem YhnY {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yai en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->Ya en(strlit "tx")tx ->
(exists iter,reached QG.entry_call start YdB iter/\lower<=clock iter/\
forall bo arr pl rows n bs c,YbR iter bo arr pl rows n bs c ->Yuq en bs(YekW tx)) /\
YgQZ en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name.
destruct(YhnX start en lower tx M R Cut Input Name)as(Origin&Width&Keys).
split;[exact Origin|split;[exact Width|]];intros p n Pn Cn j Bound.
destruct(Keys p n Pn Cn j Bound)as(key&Word&Low&High);exists key;auto.
Qed.
Theorem YhnZ {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yai en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->Ya en(strlit "tx")tx ->YgQZ en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name;exact(proj2(YhnY start en lower tx M R Cut Input Name)).
Qed.
End QcFN.
Module QcFO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon QjR QdQ QIZ Qib QnF Qca Qc2 Qlo QoY.
Definition Yhna(base top b:word 64)(bytes:N):=b=base/\bytes=w2n top-w2n base.
Theorem Yhnb {F}(start pre m:state 64 F)lower bs pl rows n bo arr c base tx log buf:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc2.fresh_tx_call pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->YbR pre bo arr pl rows n bs c ->Yuq pre bs(YekW base) ->88<=w2n base ->(forall hp,Yo pre hp ->w2n base+400<=w2n hp) ->Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ycy bs pl rows n bo arr tx log buf(Yhna base tx)m.
Proof.
intros M B U P Cut At Run C Sep Floor Room Group.
destruct(YekS start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
pose proof Group as(h&os&fs&Hp&_&_&_&TxEnd&_&_&Bl&Tr&_&G&_).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Old&_&_);pose proof(Room tx Old)as Fit.
split;[exact Group|split].
- intros hp H b bytes[-> ->];unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;lia.
- intros hp old fresh H Bl' Tr' G' r I b bytes addr len[-> ->]Seg.
destruct(Part tx log buf Group hp old fresh Bl' Tr' G')as(_&_&Bind&Ready&New).
apply in_app_or in I as[I|I];unfold YV.
+right;exact(Sep tx old Bind Ready r I addr len Seg).
+left;pose proof(New r I addr len Seg);lia.
Qed.
End QcFO.
Module QcFP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca.
Import alignment.
Import QpE Qon Qd7 QaS QcFA QcF8 QPI Qan QcFB QpT QSq Qkg Qd9 QqZ QbXA QcFC QcFN QbX6 QCH Q4M QpH QcFO Qc2 QFl Qb1 Qar QmS.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Yga first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis P:YC QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Theorem Yhnc en m decoded ts log buf:
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->lower<=clock en ->Ya en(strlit "tx")decoded ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->Ya1 m bs pl rows n bo arr ts log(BuilderKeyBuffer buf) ->Ycy bs pl rows n bo arr ts log buf(Yhna decoded ts)m.
Proof.
intros Input At Cut Name Fresh Group.
destruct(Yhn7 start first lower bo arr pl rows n bs ws M B U P Seed Body en At Cut Input)as(obj&key&End& (Tx&Cell&K&Floor&h&fp&sp&Ap&Ord&Room) &_).
unfold Ya in Name,Tx;rewrite Name in Tx;injection Tx as<-.
destruct(YhnY start en lower decoded M At Cut Input Name)as((it&Seen&Time&Blocks) &_).
destruct(Yhn6 start first lower bo arr pl rows n bs ws M B U P Seed Body it Seen Time)as(_& [_ Catalog] &_).
destruct(Yexi start first lower bo arr pl rows n bs ws en M B U P Seed Body At Cut)as(_& [_ Current] &_).
assert(Site:reached QG.entry_call start Qc2.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
apply(Yhnb start en m lower bs pl rows n bo arr ws decoded ts log buf M B U P Cut Site Fresh(Current ws eq_refl)
(Blocks bo arr pl rows n bs ws(Catalog ws eq_refl))).
- change(2701132496<=w2n decoded)in Floor;lia.
- intros hp H;unfold Yo in H;rewrite(proj1 Ap)in H;injection H as<-;exact Room.
- exact Group.
Qed.
End Guarded.
End QcFP.
Module QcFQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon QjR QdQ QIZ Qib QnF Qca Qc2 Qlo QYj.
Lemma Yhnd {F}(s:state 64 F)bs pl rows n bo arr tx log builder:Ya1 s bs pl rows n bo arr tx log builder ->YGO s bs pl rows n bo arr tx log builder ->Yo0 s bs bo arr.
Proof.
intros(top&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&ND&Gr&Range)Sep h items Bind Ready.
assert(Eq:items=old).
{ apply(YuK s h top bs _ items old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst items;intros item I b len Seg;exact(Sep top old fresh Bl Tr Gr item(in_or_app _ _ _(or_introl I))b len Seg).
Qed.
Definition Yhne(extra:word 64->N->Prop) (bo arr b:word 64)(len:N):=extra b len \/ (b=bo/\len=Yc6 bo arr).
Lemma Yhnf {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:Ycy bs pl rows n bo arr tx log buf extra s ->w2n bo<=w2n arr ->YGO s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ycy bs pl rows n bo arr tx log buf(Yhne extra bo arr)s.
Proof.
intros(G&Bounds&Apart)Order Gap.
destruct(receipt_gap_layout s bs pl rows n bo arr tx log buf G Order Gap)as(_&Fits&Sep).
split;[exact G|split].
- intros h H b len[I|I];[exact(Bounds h H b len I)|exact(Fits h H b len I)].
- intros h old fresh H Bl Tr Gr item I b len c k[Q|Q]Seg;
[exact(Apart h old fresh H Bl Tr Gr item I b len c k Q Seg)|exact(Sep h old fresh H Bl Tr Gr item I b len c k Q Seg)].
Qed.
End QcFQ.
Module QcFR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp.
Local Abbreviation price:= (Yfd "price").
Import Q5D QcFP QcFO QpE Qlo Qc2 QPI QbW Qmw QJP Qca QP8.
Definition Yhng bs pl rows n bo arr ts log buf decoded b len:=Ype bs pl rows n bo arr ts log buf b len \/Yhna decoded ts b len.
Lemma Yhnh {F}(s:state 64 F)bs pl rows n bo arr ts log buf decoded:Ycy bs pl rows n bo arr ts log buf(Yhna decoded ts)s ->Ycy bs pl rows n bo arr ts log buf(Yhng bs pl rows n bo arr ts log buf decoded)s.
Proof.
intros(G&Range&Sep).
destruct(Yeml s bs pl rows n bo arr ts log buf G)as(_&RangeH&SepH).
split;[exact G|split].
- intros h H b len[I|I];[exact(RangeH h H b len I)|exact(Range h H b len I)].
- intros h os fs H Bl Tr Gr item I b len x k[A|A];
[exact(SepH h os fs H Bl Tr Gr item I b len x k A)|exact(Sep h os fs H Bl Tr Gr item I b len x k A)].
Qed.
Import Q8J QTe Qgo Qag QeH Qa7 QjR QcFB QcF8 Qcb QcFQ.
Definition Yhni bs pl rows n bo arr ts log buf decoded:=Yhne(Yhng bs pl rows n bo arr ts log buf decoded)bo arr.
End QcFR.
Module QcFS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5 Q9D QuU Qb2f QbXD QTe QcEK QcEy QcFR QcFO QcED QcFQ QgF.
Theorem Yhnj input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key decoded storage:let reg:=YmS(Yhni bs pl rows n bo arr ts log buf decoded)key in
let small:=YmS(Ype bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YfS p ->caller_path YeE Yeb e YfS p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=w2n decoded ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key ->query_owned reg key ->Ycy bs pl rows n bo arr ts log buf reg p ->query_owned small key ->Ycy bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->YhJ ts storage p ->Ycy bs pl rows n bo arr ts log buf reg e/\
forall b len a,reg b len ->YB b len a ->w2n bo<=w2n a ->w2n(YE bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros reg small D start U P Out Site Path Cut Bo J SB Bs Arr Dec Code Fl Ts Low Buf Fit Sender Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(High:forall b len,reg b len ->w2n bs<=w2n b)by(intros b len[[[[_ H]|[->_]]|[->_]]|[->_]];lia).
assert(Own:w2n bs<=w2n(YE bs) ->reg(YE bs)64).
{ intro H;left;left;left;split;[apply QgJ.active_key_region|exact H]. }
destruct(Yenb input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:Ycy bs pl rows n bo arr ts log buf reg en)by(change(Ycy bs pl rows n bo arr ts log buf reg(Yl en));rewrite InFrame;exact L).
assert(Lse:Ycy bs pl rows n bo arr ts log buf small en)by(change(Ycy bs pl rows n bo arr ts log buf small(Yl en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(Yhmf input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:YhJ ts storage en)by(change(YhJ ts storage(Yl en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:Ycy bs pl rows n bo arr ts log buf reg bound)by(change(Ycy bs pl rows n bo arr ts log buf reg(Yl bound));rewrite OutFrame;exact Lz).
assert(Eb:YhJ ts storage bound)by(change(YhJ ts storage(Yl bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(Yenc input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root YfS p)Edge)Seen)as Rq.
destruct(YW0 start p lower bo M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Out Site)ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root YfS p))as(J0&_);rewrite J in J0;injection J0 as<-.
destruct(ordinary_edits_preserve_region input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High(conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb))))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Hi.
rewrite(EditWords _ _ a R A ltac:(lia)),(LookupWords _ _ a R A).
change(memory(Yl bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcFS.
Module QcFT.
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
Import QG QJ QnD Qaa QU Qam Qvh QSq QN3 Qkg QaN QaX Qd9 QCH QqZ QbWt QhQ Qan QaM Qai Qau QaXP QbWw QbX6 Qg5 QQ QN QT Qav QY Q6m Qaj Qab Qae QZ QPL QpH.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Definition Yhnk {F}(s:state 64 F) (tx top:word 64) :=w2n tx+400<=w2n top/\
forall p n,Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->forall j,j<w2n n ->w2n(Ygr p(n2w j)24)+8<=w2n top.
Lemma Yhnl {F}(s:state 64 F)tx top P:Yo s top ->w2n tx+400<=w2n top ->YgQZ s tx P ->Yhnk s tx top.
Proof.
intros Hp Fit(L&_);split;[exact Fit|].
intros p n B C j J;destruct(YgQa s tx p n j L B C J)as(h&fp&sp& (H&_) &_&_&End).
unfold Yo in Hp;rewrite Hp in H;injection H as<-;exact End.
Qed.
Lemma Yhnm {F}(s t:state 64 F)tx top:Yhnk s tx top ->
(forall d,d=208 \/d=216 ->Yj t tx d=Yj s tx d) ->Yhnk t tx top.
Proof.
intros(Fit&Bound)Same;split;[exact Fit|].
intros p n B C;rewrite(Same 208(or_introl eq_refl))in B;rewrite(Same 216(or_intror eq_refl))in C;exact(Bound p n B C).
Qed.
End QcFT.
Module QcFU.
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
Import QG QJ QnD Qaa QU Qam Qvh QSq QN3 Qkg QaN QaX Qd9 QCH QqZ QbWt QhQ Qan QaM Qai Qau QaXP QbWw QbX6 Qg5 QQ QN QT Qav QY Q6m Qaj Qab Qae QZ QPL QpH.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import QcFT Q7X Q7M Q1S.
Lemma Yhnn {F}(s t:state 64 F)decoded top next fp sp P:YgQZ s decoded P ->Yo s top ->YaK t next fp sp ->Ybz next fp sp ->w2n top<=w2n next ->(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->YgQZ t decoded P/\Yhnk t decoded top.
Proof.
intros(L&Keys)Hp At Ord Grow Words.
pose proof L as(p&n&widths&B&Count&Len&Sum&Stored& (h&f&st&Ap&_&Fit&Bound) &Above).
unfold Yo in Hp;rewrite(proj1 Ap)in Hp;injection Hp as<-.
assert(Header:forall d,d<=216 ->Yj t decoded d=Yj s decoded d).
{ intros d H;apply Words;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Width:forall j,j<w2n n ->memory t(Yle p(n2w j))=memory s(Yle p(n2w j))).
{ intros j J;assert(N:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Above _ N);lia|exact(Bound _ N)]. }
split;[split|].
- exists p,n,widths;split;[rewrite Header by lia;exact B|split;[rewrite Header by lia;exact Count|]].
split;[exact Len|split;[exact Sum|split]].
+eapply YbCC;[exact Stored|intros j J;apply Width;lia].
+split;[|exact Above];exists next,fp,sp;split;[exact At|split;[exact Ord|split;[lia|intros j J;specialize(Bound j J);lia]]].
- intros q count Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q count Q N j J)as(key&Cell&K);exists key;split;[|exact K].
destruct(YgQa s decoded q count j L Q N J)as(h' &_&_& (H&_) &_&Lo&Hi).
rewrite(proj1 Ap)in H;injection H as<-;rewrite Words by lia;exact Cell.
- apply(Yhnm s t decoded h(Yhnl s decoded h P(proj1 Ap)Fit(conj L Keys))).
intros d[->| ->];apply Header;lia.
Qed.
End QcFU.
Module QcFV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk ProtectedGlobal Qmx Qfz.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw Qc8 Qch Qam Qae QbT QmO QbW QaXH Qab QaX Qbw QDX QaG QaL QU Qak Qa2 QY Qc5 Qhi QMC QnD Qml QFg.
Local Example transaction_environment_observer:forallb(YaG YeE Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhno {F}(start e:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yeb e ->lower<=clock e ->Y8 e.
Proof.
intros M B U P At Cut.
refine(YkO YeE start e Yeb lower transaction_environment_observer env_init_exclusion
eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QcFV.
Module QcFW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5 Q9D QuU Qb2f QbXD QTe QcEK QcEy QcFR QcFO QcED QcFS QcFB QcF8 QpE QbW Qmw QJP QPI Qc2 Qb2u Qay QcE4 Qgo QaT Qax Qkh Qbi QcFU QcFV QcFN QbX6 QcFT.
Local Example environment_path_slots:first_before(Yfd "price")YeE(Ydg false)=Some YfS/\
spine_slot YeE(strlit "tx")(Ydg false)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qcb QcFQ QgF Qlo QYj QPO QRc Qcj.
Definition Yhnp {F}(s:state 64 F)bs pl rows n bo arr:=forall tx log buf,Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Lemma Yhnq {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yhnp s bs pl rows n bo arr.
Proof.
intros(h&old&fresh&_&_&_&_&_&_&Ts&Bl&Tr&_&Gr&_)Gap
tx' log' buf' (h' &os&fs&_&_&_&_&_&_&Ts' &_)top xs ys B T G.
rewrite Ts in Ts';injection Ts' as<-.
destruct(Yp3 s h top bs tx _ _ old fresh xs ys _ _ Bl Tr Gr B T G)as(<- & <-).
exact(Gap h old fresh Bl Tr Gr).
Qed.
End QcFW.
Module QcFX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca QFg Qb0e Qjn Qb0i Qaf Qb0h Qb0v Qcf Qao Qb0f QCE Qb1t Qbu Qbe QaN Qkh Qkg Qb0w Qbg QsL Qbp.
Import alignment.
Import Qb1u QZ.
Import SiteTracker QcA Qc4 Qdx Qeu Qax Qdd QoM Qad Qaw QbI QEA Qxx Qbu QA0 QdN Qag QagN Qasp QaP QeA QfH Qzk Qcd Qb0t Qpm Qbb Qan QaZ.
Import Q2B Qb1v Qzj Qca Qb1y Qb1w Qb1x Qah Qbg Qb0h Qkg Qb0e Qb1t Qbe Qbp QCE Qb0f Qb0i Qb0w Qb0v Qcf QaN Qc1 QcG QFg.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qay QcQ Qgj QqE QBM QeW QfU Qg8 Qly Qdi QyO Qx0 Qs6 QaH Qtq Qag QbU QfF QwP Qdf Qrj QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ QaGD QxG QaC QTA Q1c.
Import Q4P Q6p SiteTracker Qds QtO Qeq Qor QaT QHG Q2B Qb0i Qkh Qb0u QF5 QAm QaO Qbc.
Import QnD Qa4 Qb0v QCE QG Qca Qc1 Qae QtI QmO Qb0w Qbu Qb0x Qb1u Qb1v Qb1w Qb1x Qjn QFg Qzj QHT QiB Qb0e Qb0h Qkg Qbg.
Import extra.
Import QG QJ Qax Qbj QQ Qqs QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab QaZ QdK QjC QdD QbT Qsv QaS QfE Qao Qmd Qc4 QbL Qaj Qav Qaf Qaa Qah Qbr QaM QnD QFx Qan Qcd Qkc QFg Qb20 Qb29 Qb28 Qjn Qb2G Qae Qaq Qb2I Q4k QiB Qbg Qa4 Qb0w QCE QN3 QaN Qbp Qbc Qb1z Qau Qai QFl QRc Qb2Y Qb2Z Qb2W QvJ QSq Qb2T Qb2f Qag Qkg Qam Qb2h Qb2m QaNd Qb2i Qb0f Qb0h QBM QbQ Qal8 QZ.
Import Qb2K Qb1w Qb1y Qb1v Qb1u Qb2t QRk SiteTracker QZw Qd0 QcA QoZ QaG Qb3E.
 
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Definition Y3w:=Eval vm_compute in before_mark Ylp YuZ.
Definition Yhnr:=Eval vm_compute in YefQ prefix_leaf Ylp Y3w.
Definition word_local(x:varname):bool:=existsb(fun n=>bool_decide(n=x))(map strlit["al_addrs";"nal";"al_keys";"nkeys";"index";"txh"]).
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition Yhns(sh:shape):bool:=match sh with Comb(One::One::_)=>true|_=>false end.
Definition Yhnt(x:varname)(sh:shape):bool:=(negb(word_local x) ||is_one sh) && (negb(bool_decide(x=strlit "intrinsic")) ||Yhns sh).
Example guest_store_good:forallb(YcLx Yhnt)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yhnu(v:exp 64):bool:=match v with|Var Local x=>word_local x|Op _ _|panLang.Const _=>true|panLang.Load One _=>true|RField i(Var Local x)=>bool_decide(x=strlit "intrinsic") &&(i<?2)
|_=>false end.
Definition Yhnv(q:prog 64):=match q with|panLang.Store(Op asm.Add[Var Local k;panLang.Const c])v=>bool_decide(k=strlit "te") &&(w2n c<?193) &&Yhnu v|_=>false end.
Example listed_checks:forallb(YefO prefix_leaf(fun f=>YefK f||Yelo f))(spine_pieces Ylp Y3w)=true/\
forallb(fun q=>negb(YefN q) ||Yhnv q)Yhnr=true/\
forallb Yegp Yhnr=true/\
excludes_site no_mark Y40 Y3w=true/\fw[]Y3w=true/\YC0 Y3w=true/\
excludes_site no_mark clean Y3w=true/\
forallb(YaG Yhnv clean)(functions guestAst)=true/\
forallb(fun k=>forallb(Qag.entry_ok k Yegh)(functions guestAst) &&keeps_key k Yegh Y3w)(map strlit["keccak_st";"keccak_pad"])=true/\
keeps_local(strlit "te")Y3w&&nobind(strlit "te")Y3w=true/\
filter Yeh9 Yhnr=[copy_site false;copy_site true] /\
first_mark Ylp YuZ=Some YjI/\
forallb Yemg Yhnr=true/\decls_good Yhnt Y3w=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example listed_binding:exists args,Y3w=DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail.
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma one_val(v:panSem.v 64):is_one(shape_of v)=true ->exists w,v=Val w.
Proof. destruct v;cbn;[eauto|discriminate|discriminate]. Qed.
Lemma Yhnw(vs:list(panSem.v 64)):Yhns(shape_of(RStruct vs))=true ->exists w0 w1 rest,vs=Val w0::Val w1::rest.
Proof.
destruct vs as[|v0[|v1 rest]];cbn;try discriminate.
- destruct v0;cbn;discriminate.
- destruct v0,v1;cbn;try discriminate;eauto.
Qed.
Lemma Yhnx {F}(u:state 64 F)v val:Ysd Yhnt u ->Yhnu v=true ->eval u v=Some val ->list.LENGTH(flatten val)<=1.
Proof.
intros G Vo E.
destruct v as[w|k x|es|i e|nm fl|fld e|sh ad|ad|ad|op es|op es|cmp e1 e2|sh e1 e2| | |];cbn[Yhnu]in Vo;try discriminate Vo.
- cbn[eval]in E;injection E as<-;cbn;lia.
- destruct k;[|discriminate Vo].
cbn[eval]in E;pose proof(G _ _ E)as Gx;unfold Yhnt in Gx;rewrite Vo in Gx;cbn[negb orb andb]in Gx.
apply andb_true_iff in Gx as(One&_);destruct(one_val _ One)as(w& ->);cbn;lia.
- destruct e as[w|k y|es|j e'|nm fl|fld e'|sh' ad|ad|ad|op es|op es|cmp e1 e2|sh' e1 e2| | |];try discriminate Vo.
destruct k;[|discriminate Vo].
apply andb_true_iff in Vo as(Nm&Lt);apply bool_decide_spec in Nm;subst y;apply N.ltb_lt in Lt.
cbn[eval]in E;destruct(FLOOKUP(locals u)(strlit "intrinsic"))as[val0|]eqn:L;[|discriminate E].
pose proof(G _ _ L)as Gx;unfold Yhnt in Gx;rewrite(proj2(bool_decide_spec _)eq_refl)in Gx.
apply andb_true_iff in Gx as(_&Ph);cbn[negb orb]in Ph.
destruct val0 as[w|vs|nm fl];try discriminate E.
destruct(Yhnw vs Ph)as(w0&w1&rest& ->).
destruct(_<? _)%N in E;[|discriminate E];injection E as<-.
assert(I:i=0 \/i=1)by lia;destruct I as[->| ->];cbn;lia.
- destruct sh;try discriminate Vo;cbn[eval]in E.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval u ad)as[vv|];[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _);[injection E as<-;cbn;lia|discriminate E].
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate E].
destruct(wordLang.word_op _ _);cbn in E;[injection E as<-;cbn;lia|discriminate E].
Qed.
Lemma Yhny q:Yhnv q=true ->exists c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v/\w2n c<193/\Yhnu v=true.
Proof.
intros T;unfold Yhnv in T.
repeat match type of T with context[match ?z with _=>_ end]=>destruct z;try discriminate T end.
repeat rewrite andb_true_iff in T;destruct T as((Nm&Lt) &Vo).
apply bool_decide_spec in Nm;subst;apply N.ltb_lt in Lt;eexists _,_;split;[reflexivity|auto].
Qed.
Import Qb1q.
Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad x:word 64).
Hypothesis Mt:mapped t.
Hypothesis Ht:Yo t h.
Hypothesis Lt:w2n h<=w2n Yz.
Hypothesis Layout:Yb5 t st pad YG.
Hypothesis Te:Ya t(strlit "te")te0.
Hypothesis Above:w2n YG<=w2n x.
Hypothesis TeBelow:w2n te0+200<=w2n x.
Hypothesis Below:w2n x+8<=w2n h.
Hypothesis Good:Ysd Yhnt t.
Local Abbreviation body:=Y3w.
Local Abbreviation P:=(fun u:state 64 F=>memory u x=memory t x).
Lemma slot_same(u v:state 64 F):Yy v=Yy u ->P u ->P v.
Proof. clear TeBelow. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.
Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&Root&_).
intros R Mk;destruct(YNo _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y40 p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YDu no_mark Y40 call_clean_calls _ _ _ _(YP _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:Y40 f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(Yer call_mark Y40 call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU call_mark Y40 call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk'.
congruence.
Qed.
Lemma listed_dest_fresh q f args u y:reached body t q u ->YN q f args ->Y7h f args=Some y ->memb y call_names=true ->exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n Yz.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&Fw&Fl&_).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->Yeg3 f=true ->exists hp,Yo s hp/\w2n h<=w2n hp<=w2n Yz).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(Yph YegD body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(Yac _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(Yegn body t(w2n h)(proj1 Mt)HA[]q u Fw(fun z I=>match I with end)Lr)as(env&Fq&Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,My in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k&In&E);apply bool_decide_spec in E;subst k.
exact(Ok y In).
Qed.
Lemma listed_sponge q u:reached body t q u ->Yb5 u st pad YG.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&K&_).
intros At;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&Bs) & (Cp&Bp) &_).
destruct(Yal _ _ Cs body t q u(proj1 Mt)Bs At)as(_&Gs).
destruct(Yal _ _ Cp body t q u(proj1 Mt)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
 
Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\YbwZ keys k.
Proof. clear TeBelow.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args&B).
rewrite B in Lex.
destruct(Yl0 _ _ _ _ _ _ _ _ Lex)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high);
[exact(YQ _ _ _ _ Run Mt)|apply YaS|exact Lt|exact Tail].
Qed.
Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->Yhnv(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&Root&TeClean&_).
intros R Ft;destruct(YNo _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YDu no_mark clean clean_calls _ _ _ _(YP _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YP _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(Yer Yhnv clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaU Yhnv clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
congruence.
Qed.
Lemma Yhnz q:Yhnv q=true ->
(forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->w2n c<193 ->w2n te0+w2n c<dimword 64/\
(w2n te0+w2n c+8<=w2n x \/w2n x<w2n te0+w2n c)) ->Yd0 body t P q.
Proof. clear Ht Lt Layout Above Below TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&Keep&_&_&_&Decls).
intros Ts Apart;destruct(Yhny q Ts)as(c&v& -> &Lc&Vo).
destruct(Apart c v eq_refl Lc)as(Fit&Where).
intros u r w At Pu Run _.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(YiR _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:Ya u(strlit "te")te0)by(unfold Ya in*;rewrite Lte;exact Te).
assert(Off:Yyo(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))by(cbn[Yyo];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(Yae5 _ _ _ u te0 Off Tu)as A.
destruct(YcM6 Yhnt guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu&_).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _<-;exact Pu].
pose proof(Yhnx u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- rewrite(YepN _ _ _ _ W x ltac:(rewrite Ad;lia));exact Pu.
- rewrite(Yelb _ _ _ _ x W ltac:(rewrite Ad;lia));exact Pu.
Qed.
Lemma Yho0 q:Yhnv q=true ->Yd0 body t P q.
Proof.
intros Site;apply(Yhnz q Site);intros c v Eq LtC.
pose proof(w2n_lt x);split;[lia|left;lia].
Qed.
Lemma slot_memcpy q args:List.In q Yhnr ->Yegp q=true ->YN q(strlit "memcpy")args ->YcF body t P q(strlit "memcpy")args.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&_&Copies&_).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:Yeh9 q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeh9 Yhnr))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high& ->).
assert(Ea:args=Qb0x.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(Yegi u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Yegc map List.In];tauto)Enter Run Flow)as(ret& ->).
destruct(listed_copy_cursor u high At)as(keys&k&Keys&K&Room).
pose proof(proj1(Yegs _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Yego in Sh;destruct(Yega d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:Y7h(strlit "memcpy")(d::rest)=Some y)by(unfold Y7h;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(Yegj u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(YehA u keys k high vs dv nv Keys K Room Av D0 N2)as(Base&Room' &Fit);split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
cbv beta;rewrite(Keep x Below);exact Pu.
Qed.
Lemma slot_keccak q args:Yegp q=true ->YN q(strlit "keccak256")args ->YcF body t P q(strlit "keccak256")args.
Proof. clear TeBelow.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(Yegi u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Yegc map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(Yegs q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y7h(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(listed_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(Yegk u v _ b ls rt ret st pad(fun a=>a=x)(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a ->;change(w2n YG)with 2701132496 in Above;lia)ltac:(intros vs o Av N2;rewrite(Yegt u y a1 a2 p vs o Ly Av N2);split;[change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])Run)as Keep.
cbv beta;rewrite(Keep x eq_refl);exact Pu.
Qed.
Theorem Yho1:
(forall q,List.In q Yhnr ->Yhnv q=true ->Yd0 body t P q) ->spine_ok body t P Ylp body.
Proof. clear TeBelow.
intros Stores.
destruct listed_checks as(Check&Only&Shapes&_&_&Fl&_&_&_&_&_&_&Tracked&_).
apply(YefR body t P slot_same prefix_leaf _ Ylp _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only YefK q)eqn:Ro.
+intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(Ydq YefK YefL q Ro u v r(YP _ _(proj1 Mt)_ _ A)E).
+apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(YefK f)eqn:Rd.
+intros u b ls rt r v A Pu(vs&Args&Look&Tick)E _.
pose proof(YP _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(YefL f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+unfold Yelo in Cal;destruct(Yefg f)eqn:Alloc.
*intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f YefX).
{ unfold Yefg in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[YefX map List.In];tauto. }
destruct(Yeff u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret& ->).
assert(Tr:YegD q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Yemg]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(Yph YegD body t u q(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|lia])Rloc Tr)as(hu&Hu&Low&High).
destruct(Yeg2 u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_&Keep&_).
cbv beta;rewrite(Keep x ltac:(lia));exact Pu.
*pose proof Shapes as Shq;apply List.forallb_forall with(x:=q)in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem Yho2 a:
(forall q,List.In q Yhnr ->Yhnv q=true ->Yd0 body t P q) ->caller_path Ylp YjI a YuZ t ->memory a x=memory t x.
Proof.
intros Stores Path;pose proof(Yho1 Stores)as Ok.
apply(Yegy body t P Ylp
ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)YjI a _ t Path(reached_root _ _)Ok);reflexivity.
Qed.
Theorem Yho3 a:caller_path Ylp YjI a YuZ t ->memory a x=memory t x.
Proof. apply Yho2;intros q _;apply Yho0. Qed.
End Slots.
End QcFX.
Module QcFY.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import Qa7W QcX Qdf Q9q QcV QaG QY QhK QaB QcJ Qaw Qg5 Qh0 Qbf.
Definition copy_count:prog 64:=Store(increment(strlit "te")(n2w 152))(Yv6 280).
Definition Yho4:prog 64:=Store(increment(strlit "te")(n2w 144))(Yv6 272).
Definition Yho5:exp 64:=Cmp asm.NotEqual(Var Local(strlit "issc"))(Const(n2w 0)).
Definition Yho6:=If Yho5(Seq Yho4 copy_count)Skip.
Definition Yho7:=match find_binding(strlit "issc")Yai with Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Local Opaque Yh evaluate Yho7.
Lemma Yho8 {F} (s t:state 64 F)ret:evaluate(Yi guestFn_tx_is_setcode,s)=(Some(panSem.Return ret),t) ->exists tag,eval s(Yv6 0)=Some(ValWord tag) /\ret=ValWord(if decide(tag=n2w 4)then n2w 1 else n2w 0).
Proof.
intro E;change(evaluate(Seq(If(Cmp asm.Equal(Yv6 0)(Const(n2w 4))) (panLang.Return(Const(n2w 1)))Skip)(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
fold(eval s(Yv6 0))in E;destruct(eval s(Yv6 0))as[[[tag]| |]|]eqn:Tag;try discriminate E.
exists tag;split;[reflexivity|];cbn[asm.word_cmp ValWord]in E;destruct(decide(tag=n2w 4))as[->|Neq].
- change(evaluate(panLang.Return(Const(n2w 1)),s))with(evaluate(panLang.Return(Const(n2w 1)),s))in E.
rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
- assert(Off:bool_decide(tag=n2w 4)=false)by(destruct(bool_decide(tag=n2w 4))eqn:O;[apply bool_decide_spec in O;contradiction|reflexivity]).
rewrite Off in E;rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
Qed.
Import Qa0 QdU.
Lemma Yho9 {F} (s t:state 64 F):evaluate(copy_count,s)=(None,t) ->exists te count,Ya s(strlit "te")te/\eval s(Yv6 280)=Some(ValWord count) /\Yj t te 152=panSem.Word count.
Proof.
intro E;destruct(YtR _ _ _ _ E)as(v&V).
destruct(Yg4 _ _ _ V)as(count& ->).
destruct(FLOOKUP(locals s)(strlit "te"))as[[[te]| |]|]eqn:Te.
- pose proof(YbK _ _ _ _ _ _(Ybe s _ te(n2w 152)Te)V E)as(_&Store&_).
exists te,count;auto.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
Qed.
End QcFY.
Module QcFZ.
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
Import QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QN3 Qb1q QQ QZ Qa0 QaN Qaa.
Import alist.
Import QcFY Q9q QY Qah Qa0 Qafz Q6m.
Lemma YhoA {F}(s t:state 64 F)tx pc ls rt v:code s=Yh ->Ya s(strlit "tx")tx ->Yj s tx 0<>panSem.Word(n2w 4) ->QJ.entry_call s(strlit "tx_is_setcode")[Var Local(strlit "tx")]pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->v=ValWord(n2w 0) /\memory t=memory s.
Proof.
intros C Tx Diff(vs&Args&L&_)Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tx in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(Yi guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
destruct(YdU9 s _ _ _ _ _ _ _ _ C Fn L)as(-> & -> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(T:Ya en(strlit "tx")tx)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yho8 en t v Run)as(tag&Read& ->).
assert(Tag:Yj s tx 0=panSem.Word tag)by(exact(YbCb en tx 0 tag T Read)).
split;[destruct(decide(tag=n2w 4))as[->|];[contradiction|reflexivity]|].
exact(f_equal fst(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)
(Yi guestFn_tx_is_setcode)eq_refl en t _ C Run)).
Qed.
End QcFZ.
Module QcFa.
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
Import QU QcFX QcFY QcFZ Qci Qbp Qam QHG SiteTracker Qeq Qkg QaN QQ Qaa QJ Qaf QY QN QoM Qjn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YhoB:=before_mark Ylp Yho7.
Definition YhoC:=DecCall(strlit "issc")One(strlit "tx_is_setcode")[Var Local(strlit "tx")]
(Seq Yho6 YhoB).
Definition YhoD(q:prog 64):bool:=match q with|panLang.Store dst _=>match Yyo(strlit "te")dst with Some n=>n=?152|None=>false end|_=>false end.
Example listed_guard_sites:binding_before_sites(Yfd "issc")YhoD Y3w=Some YhoC/\
forallb(fun q=>negb(YhoD q))(subs YhoB)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhoE {F}(t:state 64 F):mapped t ->
(forall s,caller_path(Yfd "issc")YhoC s Y3w t ->exists tx,Ya s(strlit "tx")tx/\Yj s tx 0<>panSem.Word(n2w 4)) ->forall u,~reached Y3w t copy_count u.
Proof.
intros M NonType u At.
assert(Lex:lreach Y3w t copy_count u)by(exact(slot_te_in_root t M _ _ u At eq_refl)).
destruct listed_guard_sites as(Find&NoLater).
destruct(YeaM _ _ _ _ t u _ Find Lex eq_refl)as(s&Path&Tail).
destruct(NonType s Path)as(tx&Name&Diff).
destruct(Yl0 _ _ _ _ _ _ _ _ Tail)as[(Bad&_)|(pc&ls&rt&val&z&Ent&Run&_&Way)];[discriminate Bad|].
pose proof(YP _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))as C.
destruct(YhoA s z tx pc ls rt val C Name Diff Ent Run)as(-> &_).
destruct(lreach_seq _ _ _ _ _ Way)as[(Bad&_)|[Inside|(last&_&Later)]];[discriminate Bad| |].
- destruct(YdOR _ _ _ _ _ _ Inside)as[(Bad&_)|(w&Guard&Child)];[discriminate Bad|].
assert(Off:w=n2w 0).
{ unfold Yho5 in Guard;cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;injection Guard;auto. }
subst w;change(lreach panLang.Skip(set_var(strlit "issc")(ValWord(n2w 0))(set_locals(locals s)z))copy_count u)in Child.
pose proof(lreach_sub _ _ _ _ Child)as Bad;destruct Bad as[Bad|[]];discriminate Bad.
- pose proof(lreach_sub _ _ _ _ Later)as Member.
apply List.forallb_forall with(x:=copy_count)in NoLater;[discriminate NoLater|exact Member].
Qed.
End QcFa.
Module QcFb.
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
Import QU QcFX QcFY QaN Qan Qcd QQ Qae Qad QZ QZw Qjn QoZ QY QJ Qaf QN QoM.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YhoF q:=match q with|panLang.Store dst _=>match Yyo(strlit "te")dst with|Some off=> (off+8<=?152) || (152<?off)|None=>true end|_=>true end.
Example listed_count_writers:filter(fun q=>Yhnv q&&negb(YhoF q))Yhnr=[copy_count].
Proof. vm_compute;reflexivity. Qed.
Theorem YhoG {F}(t a:state 64 F)h te st pad:mapped t ->Yo t h ->w2n h<=w2n Yz ->Yb5 t st pad YG ->Ya t(strlit "te")te ->w2n YG<=w2n te ->w2n te+200<=w2n h ->Ysd Yhnt t ->(forall u,~reached Y3w t copy_count u) ->caller_path Ylp YjI a YuZ t ->Yj a te 152=Yj t te 152.
Proof.
intros M H Lim Layout Te Low Room Good No Path;set(x:=(te+n2w 152)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply Yq;pose proof(w2n_lt h);lia).
change(memory a x=memory t x).
apply(Yho2 t h st pad x M H Lim Layout ltac:(lia)ltac:(lia)a);[|exact Path].
intros q InQ Site;destruct(YhoF q)eqn:Other.
- apply(Yhnz t te x M Te Good q Site);intros c v ->Size.
cbn[YhoF Yyo]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>Yhnv q&&negb(YhoF q))Yhnr)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
intros u r z At _ _ _;exact(False_rect _(No u At)).
Qed.
End QcFb.
Module QcFc.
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
Import QCE QN3 Qbu Qan Qcd Qae Qad QZ QoZ QSq QU QcFX QcFY QcFZ Qci Qbp Qam QHG SiteTracker Qeq Qkg QaN QQ Qaa QJ Qaf QY QN QoM Qjn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcFa QcFb QZw.
Lemma YhoH {F} root(start:state 64 F)P early late p q:first_before early late p=Some q ->spine_ok root start P late p ->spine_ok root start P early p.
Proof.
induction p;cbn[first_before spine_ok];intros Found Ok;lazymatch type of Found with context[if early ?node then _ else _]=>destruct(early node)eqn:Hit end;try exact I;lazymatch type of Found with context[if late ?node then _ else _]=>destruct(late node)eqn:Stop end;try discriminate Found.
all:try solve[apply IHp;assumption].
all:destruct Ok as[Head Tail];split;[exact Head|first[eapply IHp2|eapply IHp];eassumption].
Qed.
Example listed_tag_prefix:first_before(Yfd "issc")Ylp Y3w=Some YhoC/\
spine_slot(Yfd "issc")(strlit "tx")Y3w=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhoI {F}(t s:state 64 F)h te tx st pad:mapped t ->Yo t h ->w2n h<=w2n Yz ->Yb5 t st pad YG ->Ysd Yhnt t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->caller_path(Yfd "issc")YhoC s Y3w t ->Ya s(strlit "tx")tx/\Yj s tx 0=Yj t tx 0.
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Path.
destruct listed_tag_prefix as(Find&Slots).
split;[unfold Ya;rewrite(YxA _ _ _ _ _ _ Path Slots);exact Tx|].
unfold Yj;rewrite(proj1 WORD_ADD_0).
set(P:=fun u:state 64 F=>memory u tx=memory t tx).
assert(Ok:spine_ok Y3w t P Ylp Y3w).
{ apply(Yho1 t h st pad tx M H Lim Lay Low ltac:(lia)).
intros q Member Site;apply(Yhnz t te tx M Te Good q Site);intros c v Eq Size.
pose proof(w2n_lt h);split;[lia|right;lia]. }
apply(YeaV Y3w t P ltac:(intros u v Eq Pu;unfold P in*;rewrite(f_equal(@memory _ _)Eq:memory v=memory u);exact Pu)_ _ _ _ _ Path(reached_root _ _)(YhoH _ _ P _ _ _ _ Find Ok));reflexivity.
Qed.
Theorem YhoJ {F}(t a:state 64 F)h te tx st pad:mapped t ->Yo t h ->w2n h<=w2n Yz ->Yb5 t st pad YG ->Ysd Yhnt t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->Yj t tx 0<>panSem.Word(n2w 4) ->Yj t te 152=panSem.Word(n2w 0) ->caller_path Ylp YjI a YuZ t ->Yj a te 152=panSem.Word(n2w 0).
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Different Zero Path.
transitivity(Yj t te 152);[apply(YhoG t a h te st pad M H Lim Lay Te ltac:(lia)Room Good);[|exact Path]|exact Zero].
apply(YhoE t M);intros s Way.
destruct(YhoI t s h te tx st pad M H Lim Lay Good Te Tx Low Older Room Way)as(Name&Same).
exists tx;rewrite Same;auto.
Qed.
End QcFc.
Module QcFd.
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
Import QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QN3 Qb1q QQ QZ Qa0 QaN Qaa Qb2i QiF QoI Qb3E QoZ QaL QbX9 QFg Qam QbXB Q0N Qb2k Qcf QbWm Qfw Qvg Qag Qah.
Definition YhoK(e:exp 64):option N:=match vsize[]e with Some n=>Some n|None=>value_bound e end.
Lemma YhoL {F}(s:state 64 F)e v n:Ysd Yn4 s ->YhoK e=Some n ->eval s e=Some v ->list.LENGTH(flatten v)<=n.
Proof.
intros Good Bound E;unfold YhoK in Bound;destruct(vsize[]e)eqn:Static.
- injection Bound as<-;rewrite(Ydj9[]s e v n0 ltac:(intros x sh Bad;discriminate Bad)E Static);lia.
- rewrite QoI.LENGTH_length;exact(YdB8 s e n v Good Bound E).
Qed.
Fixpoint bounded_record_prefix(n:nat)(key:mlstring)(limit:N)(mark:prog 64->bool)(p:prog 64)
:option(prog 64):=match n with O=>Some p|S rest=>match p with Seq put tail=>if mark p then None else match Yenh key put with Some(off,e)=>match YhoK e with Some count=>if w2n off+8*count<=?limit then bounded_record_prefix rest key limit mark tail else None|None=>None end|None=>None end|_=>None end end.
Theorem YhoM {F} n key limit mark p tail:bounded_record_prefix n key limit mark p=Some tail ->forall(s cut:state 64 F)base a,mapped s ->Ysd Yn4 s ->Ya s key base ->w2n base+limit<=w2n a ->evaluate(before_mark mark p,s)=(None,cut) ->exists u,reached p s tail u/\evaluate(before_mark mark tail,u)=(None,cut) /\
locals u=locals s/\globals u=globals s/\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn[bounded_record_prefix];intros Found s cut base a M Good K High Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(Yenh key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(YhoK rhs)as[count|]eqn:Width in Found;[|discriminate Found].
destruct(w2n w+8*count<=?limit)eqn:Bound in Found;[apply N.leb_le in Bound|discriminate Found].
cbn[before_mark]in Run;rewrite Off in Run;destruct(Ya3 _ _ _ _ Run)as(mid&Put&Rest).
pose proof(Yeni _ _ _ _ Id)as ->.
destruct(Y0F _ _ _ _ Put)as(v&Val).
pose proof(YhoL s rhs v count Good Width Val)as Len.
destruct(YepO s mid _ rhs(base+w)%w v M(Ybe s _ _ w K)Val Put)as(G&W).
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite<-(n2w_w2n w)at 1;apply Yq;pose proof(w2n_lt a);lia).
specialize(W a ltac:(rewrite D;lia)).
pose proof(proj1(Ybl _ _ _ _ Put))as L.
assert(Km:Ya mid key base)by(unfold Ya;rewrite L;exact K).
assert(Gm:Ysd Yn4 mid)by(unfold Ysd;rewrite L;exact Good).
destruct(IH _ Found mid cut base a(YQ _ _ _ _ Put M)Gm Km High Rest)as(u&Site&E&Lu&Gu&Wu).
exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
Example environment_authorization_fields:bounded_record_prefix 6(strlit "te")152 YDl YbxB=Some YgQf.
Proof. vm_compute;reflexivity. Qed.
Theorem YhoN {F}(s u:state 64 F)te:mapped s ->Ysd Yn4 s ->Ya s(strlit "te")te ->w2n te+152<dimword 64 ->caller_path YDl Yno u YbxB s ->memory u(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Fit Path;set(a:=(te+n2w 152)%w).
assert(Pos:w2n a=w2n te+152)by(unfold a;apply Yq;lia).
destruct(YfJ _ _ _ _ _ Path)as(cut&Run&Same).
destruct(YhoM _ _ _ _ _ _ environment_authorization_fields s cut te a M Good Te ltac:(lia)Run)as(mid&Visit&Tail&_&_&Words).
destruct array_cut_shapes as(_&_&_&Find&_&_&Mark).
destruct(Yenk _ _ _ _ Find mid cut Tail)as(at_array&last&Way&Rem&Mem&_).
rewrite(before_target _ _ Mark),evaluate_eqn in Rem;injection Rem as<-.
assert(C:code mid=Yh)by(exact(YP _ _(proj1 M)_ _ Visit)).
destruct environment_count_cut as(_&_&Check).
assert(No:YbkD YgQf mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(YgPe _ _ _ mid a _ _ _ _ C(YcSu _ _ mid a C No 8)Way(reached_root _ _)Check)as Word.
change(memory u a=memory s a);rewrite<-(f_equal fst Same:memory cut=memory u),Mem,Word;exact Words.
Qed.
Import Qb1r QZw QaX Qab Qkg Qae Qad.
Theorem YhoO {F}(s u t:state 64 F)te array n:mapped s ->Ysd Yn4 s ->Ya s(strlit "te")te ->w2n te+200<=w2n array ->caller_path YDl Yno u YbxB s ->Yo u array ->w2n array<=w2n Yz ->Ya u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->follows_route(binding_tail::YbwB)Yno u YuZ t ->memory t(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Gap Path Hu Limit Nal Fit(q&b& [= <-] &Edge&Build).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))as Mu.
destruct(Ybwm u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
assert(Off:w2n(te+n2w 152)%w=w2n te+152)by(apply Yq;pose proof(w2n_lt array);lia).
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))).
rewrite(Yelg b t array(te+n2w 152)%w Mb Arr ltac:(lia)Build),Mem.
exact(YhoN s u te M Good Te ltac:(pose proof(w2n_lt array);lia)Path).
Qed.
Import QaNV QY.
Example environment_allocation_sizes:decls_good Yn4 Yeb=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhoP {F}(e u t:state 64 F)te array n:mapped e ->Ysd Yn4 e ->Yo e te ->aligned 3 te ->w2n te+200<=w2n array ->caller_path YDl Yno u Yeb e ->Yo u array ->w2n array<=w2n Yz ->Ya u(strlit "nal")(n2w n) ->
(n+1)*8<dimword 64 ->follows_route(binding_tail::YbwB)Yno u YuZ t ->Yj t te 152=Word(n2w 0).
Proof.
intros M Good Hp Al Room Path Hu Limit Nal Fit Route.
pose proof(proj2 after_edit_shape)as Shape;rewrite Shape in Path.
destruct(YPw YDl Yno u e(strlit "te")One(strlit "te_new") []YbxB eq_refl Path)as(pc&ls&rt&val&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "te_new")=Some([],(Yi guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YcRf(set_locals ls(dec_clock e))z te val(proj1 M)Hp Al
ltac:(pose proof(w2n_lt array);lia)Run)as(-> &Zero).
lazymatch type of Tail with caller_path _ _ _ _ ?state=>set(b:=state)in*end.
rewrite<-Shape in Edge.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as At.
pose proof(proj1(YcM6 Yn4 guest_sizes_good _ _ _ _(proj1 M)environment_allocation_sizes Good At))as Gb.
assert(Tb:Ya b(strlit "te")te)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Yj;rewrite(YhoO b u t te array n(path_mapped _ _ _ _ M At)Gb Tb Room Tail Hu Limit Nal Fit Route);exact Zero.
Qed.
End QcFd.
Module QcFe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca QFg Qb0e Qjn Qb0i Qaf Qb0h Qb0v Qcf Qao Qb0f QCE Qb1t Qbu Qbe QaN Qkh Qkg Qb0w Qbg QsL Qbp.
Import alignment.
Import Qb1u QZ.
Import SiteTracker QcA Qc4 Qdx Qeu Qax Qdd QoM Qad Qaw QbI QEA Qxx Qbu QA0 QdN Qag QagN Qasp QaP QeA QfH Qzk Qcd Qb0t Qpm Qbb Qan QaZ.
Import Q2B Qb1v Qzj Qca Qb1y Qb1w Qb1x Qah Qbg Qb0h Qkg Qb0e Qb1t Qbe Qbp QCE Qb0f Qb0i Qb0w Qb0v Qcf QaN Qc1 QcG QFg.
Import finite_map alist.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qay QcQ Qgj QqE QBM QeW QfU Qg8 Qly Qdi QyO Qx0 Qs6 QaH Qtq Qag QbU QfF QwP Qdf Qrj QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ QaGD QxG QaC QTA Q1c.
Import Q4P Q6p SiteTracker Qds QtO Qeq Qor QaT QHG Q2B Qb0i Qkh Qb0u QF5 QAm QaO Qbc.
Import QnD Qa4 Qb0v QCE QG Qca Qc1 Qae QtI QmO Qb0w Qbu Qb0x Qb1u Qb1v Qb1w Qb1x Qjn QFg Qzj QHT QiB Qb0e Qb0h Qkg Qbg.
Import extra.
Import QG QJ Qbj QQ Qqs QcU QmV QCH Qvh QFJ Qbw QU QN QT Qaw Qad QbI Qay Qab QaZ QdK QjC QdD QbT Qsv QaS Qao Qc4 Qaj Qav Qaf Qaa Qah Qbr QaM QnD QFx Qan Qcd Qkc Qb29 Qb28 Qae Qb2I Q4k QiB Qbg Qa4 Qb0w QCE QaN Qbp Qbc Qb1z Qai QFl QRc Qb2Y Qb2Z Qb2W QvJ Qb2T Qb2f Qkg Qb2m QaNd Qb2i Qb0f Qb0h QBM QbQ.
Import Qb2K Qb1w Qb1y Qb1v Qb1u QRk SiteTracker Qd0 QcA QaG Qb3E.
Import Qb2E Qb2B QcFX QbXB QbXA QbXC QbWw Q4K Q3V Qb2G QbWv QbWu Qb20 Qfl Qrh QbL Qco Qmd Qag Q0N QZw QFg QaX QN3 QSq Qax QcG QoZ Qam Qjn Qg5 Qb2t Qb2h Qcw Qal8 QfE Qaq QRv Q4y Qix QfR QxU QbE Qj1 Qch QbX6 QaXP Q6m Qau QY QZ.
Open Scope N_scope.
Fixpoint route_marks_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>negb(mark p) &&(match d with seq_second|binding_tail|declaration_tail=>true|_=>false end) &&match descend d p with Some q=>route_marks_off rest mark q|None=>false end end.
Example lr_checks:first_before YDl Ylp Yeb=Some Yno/\
first_before(Yfd "al_keys")Ylp Yno=Some YuZ/\
route_marks_off(binding_tail::YbwB)(Yfd "al_keys")Yno=true/\
spine_slot Ylp(strlit "al_addrs")YuZ=true/\spine_slot Ylp(strlit "nal")YuZ=true/\
spine_slot(Yfd "al_keys")(strlit "te")Yno=true/\
YjY[]YuZ=true/\Yhm YuZ=true/\
excludes_site Yl1 YEi YuZ=true/\
forallb(YaG(Yfd "m")QcG.writer_family)(functions guestAst)=true/\
Yfd "m" YjI=true/\
keeps_key(strlit "heap_ptr")(fun _=>false)YTP=true/\
decls_good Yhnt QG.entry_call=true/\
spine_slot Ylp(strlit "nkeys")YuZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhoQ {F} mark target(u s:state 64 F)k sh e b:mark(Dec k sh e b)=false ->caller_path mark target u(Dec k sh e b)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Lemma YhoR {F} ds mark goal(t:state 64 F):forall p s,route_marks_off ds mark p=true ->unique_route ds mark p goal ->caller_path mark goal t p s ->follows_route ds p s goal t.
Proof.
induction ds as[|d rest IH];intros p s Off U Path.
- cbn[unique_route]in U;destruct U as[->Mk].
inversion Path;subst;first[split;reflexivity|congruence].
- cbn[route_marks_off]in Off;repeat rewrite andb_true_iff in Off;destruct Off as((Nm&Kd) &Rest).
apply negb_true_iff in Nm.
cbn[unique_route]in U;destruct(descend d p)as[q|]eqn:D;[|contradiction].
destruct d;try discriminate Kd;destruct p;try discriminate D;cbn[descend]in D;injection D as<-.
+destruct(YxT _ _ _ _ _ _ Nm Path)as(mid&E&P').
exists p2,mid;split;[reflexivity|split;[exact(seq_right_run _ _ _ _ E)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(YhoQ _ _ _ _ _ _ _ _ Nm Path)as(v&Ev&Sh&P').
eexists _,_;split;[reflexivity|split;[exact(dec_run _ _ _ _ _ _ Ev Sh)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(YPw _ _ _ _ _ _ _ _ _ Nm Path)as(pc&ls&rt&val&z&_&_&Edge&P').
eexists _,_;split;[reflexivity|split;[exact Edge|exact(IH _ _ Rest(proj2 U)P')]].
Qed.
Definition YhoS(p:prog 64):=match p with|DecCall k One f _ _=>bool_decide(k=strlit "al_addrs") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example array_alloc_closed:forallb(YaG YhoS Yl4)(functions guestAst)=true/\
forallb(YaG YhoS Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhoT {F}(start u:state 64 F)lower hp:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yno u ->lower<=clock u ->Yo u hp ->aligned 3 hp/\w2n hp<=w2n Yz.
Proof.
intros M B U P At Cut Ptr.
destruct array_alloc_closed as(C&I).
assert(A:Y8 u).
{ refine(YkO YhoS start u Yno lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_&_&_&Al&_).
unfold Yo in Ptr;rewrite Ptr in H;injection H as<-;exact(conj Al Lim).
Qed.
Lemma YhoU {F}(a sn s1:state 64 F)mv tab:mapped a ->Yo a mv ->w2n mv<=w2n Yz ->reached YjI a YtD sn ->child_run YtD sn YKI s1 ->Yo sn tab ->
(forall k,k<>strlit "aa" ->k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals a)k) /\w2n mv+176<=w2n tab<=w2n Yz/\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(Yeng a sn(proj1 M)At)as(cont&bound& [= <-] &Binds&Tail).
change(follows_route(List.repeat seq_second 7)YZV bound YtD sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]YZV)a YZV bound)in Binds.
assert(Fn:FLOOKUP Yh(strlit "msg_new")=Some([],(Yi guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~QJ.entry_call a(strlit "msg_new")[]YZV ls rt).
{ intros ls rt(vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(Yeo2 a bound(strlit "m")(strlit "msg_new")[]YZV mv M H Lim eq_refl Diff Binds)as(pc&ls&rt&ret&z& (vs&Args&Look&Tick) &Run& -> &Older&top&Top&Grow&Max).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt& ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in*.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Run M)).
destruct(Yenm 7(strlit "m")176(fun _=>false)YZV YtD message_stores_checked b sn mv Tail Mb
ltac:(apply YaS)ltac:(change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))as(Lsn&Gsn&_&_&Low).
unfold Yo in Htab;rewrite Gsn in Htab;change(Yo z tab)in Htab.
unfold Yo in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(YelM mv(n2w 176));change(w2n(n2w 176:word 64))with 176;change(w2n Yz)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(Yo z top)in Top;unfold Yo in Top;rewrite Htab in Top;injection Top as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP Yh(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yi guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~QJ.entry_call sn(strlit "htab_new")(YGU 20 32)YKI ls rt).
{ intros ll rr(vv&_&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(Yeo2 sn s1(strlit "aa")(strlit "htab_new")(YGU 20 32)YKI tab Ms ltac:(unfold Yo;rewrite Gsn;exact Htab)Max eq_refl Daa Edge)as(pc2&ls2&rt2&ret2&z2&_&_&E2&Old2&_).
split;[intros k Ka Km;rewrite E2,YgA by(intro Q;apply Ka;exact(eq_sym Q));change(FLOOKUP(locals sn)k=FLOOKUP(locals a)k);rewrite Lsn;unfold b;rewrite YgA by(intro Q;apply Km;exact(eq_sym Q));reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.
Example loop_keeps:QcA.keeps_local(strlit "al_addrs")YTP=true/\QcA.keeps_local(strlit "nal")YTP=true/\
forallb(Qag.entry_ok(strlit "heap_ptr")(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Lemma YhoV {F}(u t:state 64 F)array n:code u=Yh ->Yo u array ->w2n array<=w2n Yz ->Ya u(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->follows_route(binding_tail::YbwB)Yno u YuZ t ->Yo t(Yab array(n2w((n+1)*8))) /\Ya t(strlit "al_addrs")array/\Ya t(strlit "nal")(n2w n) /\
w2n array+(n+1)*8<=w2n(Yab array(n2w((n+1)*8))) /\w2n(Yab array(n2w((n+1)*8)))<=w2n Yz.
Proof.
intros C H Fit Nl Small(q&u1& [= <-] &Edge&Path).
destruct(Ybwm u u1 array n C H Fit Nl Small Edge)as(A&Room&Limit&_&G&L).
destruct loop_keeps as(Ka&Kn&Closed).
assert(Kloop:Qag.keeps_key(strlit "heap_ptr")(fun _=>false)YTP=true)by(vm_compute;reflexivity).
rewrite address_builder_code in Path.
destruct Path as(q2&w1& [= <-] &E1&q3&w2& [= <-] &E2&q4&w3& [= <-] &E3&q5&w4& [= <-] &E4&_& ->).
inversion E1;subst;match goal with S:?l=(None,_)|- _=>lazymatch l with context[Ybvd]=>destruct(Ybl _ _ _ _ S)as(L1&G1)end end.
inversion E2;subst;inversion E3;subst.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yno u)Edge)E1)E2)E3)as Rst.
pose proof(YP _ _ C _ _ Rst)as Cst.
inversion E4;subst;match goal with R:?f(YTP,?st)=(None,?fin)|- _=>pose proof(Yar(strlit "heap_ptr")(fun _=>false)Closed(YTP,st)Cst Kloop _ _ R)as Kh;pose proof(YeJ(strlit "al_addrs")(YTP,st)Ka _ _ R(or_introl eq_refl))as La;pose proof(YeJ(strlit "nal")(YTP,st)Kn _ _ R(or_introl eq_refl))as Ln end.
cbn[snd]in Kh,La,Ln.
split;[|split;[|split;[|split;[exact Room|exact Limit]]]].
- unfold Yo;rewrite Kh;change(FLOOKUP(globals w1)(strlit "heap_ptr")=Some(ValWord(Yab array(n2w((n+1)*8)))));rewrite G1,G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite La,!YgA by(unfold YuX;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite Ln,!YgA by(unfold YuX;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[Q|_];[discriminate Q|exact Nl].
Qed.
Lemma YhoW(array:word 64)j:w2n array+8*j+8<dimword 64 ->w2n(Ygr array(n2w j)8)=w2n array+8*j.
Proof. intros B;unfold Ygr;rewrite word_mul_n2w,Yq;lia. Qed.
 
Definition YhoX {F}(u:state 64 F)(array:word 64):=exists n be key,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\
FLOOKUP(globals u)(strlit "be")=Some(ValWord be) /\memory u(be+n2w 32)%w=panSem.Word key/\
w2n key+27<=w2n array/\w2n YG<=w2n key/\
(0<n ->exists tx records,Ya u(strlit "tx")tx/\YR7 u tx records array array n/\
Yj u tx 216=panSem.Word(n2w n) /\YcrS u tx).
 
Theorem YhoY {F}(start e a:state 64 F)lower mv tx:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ysd Yhnt start ->reached QG.entry_call start Yeb e ->caller_path Ylp YjI a Yeb e ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->Ya e(strlit "tx")tx ->YgQZ e tx(fun k=>w2n YG<=w2n k) ->
(forall u array,caller_path YDl Yno u Yeb e ->Yo u array ->YhoX u array) ->warming_listed_rows a/\exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros M B U Sv Gs Re Path Ta Ha Hl Tx K Inputs.
set(P0:=fun k:word 64=>w2n YG<=w2n k).
destruct lr_checks as(F1&F2&Off&SlA&SlN&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&SlK).
destruct output_floor_checks as(_&Closed&_).
destruct(YwK _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(YP _ _(proj1 M)_ _ Ru)as Cu.
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(Ybwp start u Yno M B eq_refl Ru)as(array&H&ArrLo&_).
assert(Hu:Yo u array)by exact H.
destruct(YhoT start u lower array M B U Sv Ru Tu Hu)as(Al&Lim).
destruct(Inputs u array PE Hu)as(n&be&key&Nl&Small&Be&Cell&Low&BeneK&Rows).
 
pose proof K as(L&_).
pose proof L as(p' &n' &ws&_&_&_&_&_& (hp&fp&sp&Ptr&Ok&Room&Region) &_).
assert(Band:YgQh e tx hp).
{ split;[exact Room|].
intros q nn Bq Bn j J;destruct(YgQa e tx q nn j L Bq Bn J)as(hp' &fp' &sp' &Ptr' &_&_&Hi).
destruct Ptr as(Hp&_);destruct Ptr' as(Hp' &_);rewrite Hp in Hp';injection Hp' as<-;exact Hi. }
assert(He:exists h,Yo e h/\w2n hp<=w2n h/\w2n h<=w2n Yz).
{ exists hp;split;[exact(proj1 Ptr)|split;[lia|destruct Ok as(_&Up&_);change(w2n hp<=2952790016)in Up;change(w2n hp<=2952790016);lia]]. }
destruct(YgQj start e u tx hp P0 M Re PE Tx(proj2 K)Band He)as(Txu&Ku).
set(stop:=Yab array(n2w((n+1)*8))).
 
destruct(YwK _ _ _ _ _ _ _ PU F2)as(t&PUT&PTA).
pose proof(YhoR _ _ _ t Yno u Off address_array_route PUT)as Route.
destruct(YhoV u t array n Cu Hu Lim Nl Small Route)as(Ht&Aat&Nat&RoomS&LimS).
fold stop in Ht,RoomS,LimS.
assert(ArrStop:w2n array<=w2n stop)by lia.
assert(Rows':n=0 \/exists records,Ya u(strlit "tx")tx/\YR7 u tx records array stop n/\YgQ2 u records n P0).
{ destruct(N.eq_dec n 0)as[Z|NZ];[left;exact Z|right].
destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&_).
unfold Ya in Tx',Txu;rewrite Txu in Tx';injection Tx' as<-.
exists records;split;[exact Txu|split;[exact(YgQA u tx records array array stop n Ins ArrStop)|]].
destruct Ins as(B208&_&_).
pose proof(Ku records(n2w n)B208 G216)as Kr.
rewrite w2n_n2w,N.mod_small in Kr by(change(dimword 64)with 18446744073709551616 in*;lia);exact Kr. }
assert(KeyStop:w2n key+27<=w2n stop)by lia.
assert(Ss:w2n(Yab array(n2w((n+1)*8)))<=w2n stop)by(unfold stop;lia).
assert(Arr:YNt t stop array(n+1) /\YgQ3 t array(n+1)P0).
{ destruct Rows' as[Z|(records&Txr&Ins&Kr)].
- exact(YgQ9 u t tx(n2w 0)array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_introl Z)Route).
- exact(YgQ9 u t tx records array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_intror(conj Txr(conj Ins Kr)))Route). }
destruct Arr as(Bounded&Keyed).
 
destruct(YgPz start u array M B Ru Hu)as(te0&Teu&TeR).
assert(Tet:Ya t(strlit "te")te0)by(unfold Ya in*;rewrite(YxA _ _ _ _ _ _ PUT SlTe);exact Teu).
pose proof(Yn _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PUT))as Rt.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(Yelv start e YuZ t M B Re(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PUT)))as Lay.
destruct(YcM6 Yhnt guest_store_good QG.entry_call start YuZ t(proj1 M)Decls Gs Rt)as(Gt&_).
 
assert(NoInit:forall q st args,reached YuZ t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaU _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
assert(Ft:YjJ(Yky(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(Ynf YuZ t(w2n stop)(proj1 Mt)NoInit(Yfd "m")ExM Marks Pure Ft YjI a(cut_path_reaches _ _ _ _ _ PTA)ObsM)as(ha&Hha&Lha&_).
unfold Yo in Ha;rewrite Ha in Hha;injection Hha as<-.
pose proof(path_mapped _ _ _ _ Mt(cut_path_reaches _ _ _ _ _ PTA))as Ma.
assert(Aa:Ya a(strlit "al_addrs")array)by(unfold Ya in*;rewrite(YxA _ _ _ _ _ _ PTA SlA);exact Aat).
assert(Na:Ya a(strlit "nal")(n2w n))by(unfold Ya in*;rewrite(YxA _ _ _ _ _ _ PTA SlN);exact Nat).
 
assert(Nk:exists k,Ya t(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(N.eq_dec n 0)as[Z|NZ].
- subst n;exists 0;split;[exact(YemL u t array Cu Hu Lim Nl Route)|lia].
- destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&Lw).
exact(YemP u t tx' records array n be key Cu Hu Lim Small Tx' Nl Be Cell Low Ins(or_intror(conj Lw G216))Route). }
split;[|destruct Nk as(k&Nkt&Kb);exists k;split;[unfold Ya in*;rewrite(YxA _ _ _ _ _ _ PTA SlK);exact Nkt|exact Kb]].
 
intros sn s1 tab Rsn Edge Htab.
destruct(YhoU a sn s1 mv tab Ma Ha Hl Rsn Edge Htab)as(Loc&Room2&Older).
pose proof(path_mapped _ _ _ _ Ma(reached_child _ _ _ _ _ _ Rsn Edge))as M1.
exists(n2w n);split;[rewrite Loc by discriminate;exact Na|].
split;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616 in*;lia);change(dimword 64)with 18446744073709551616 in Small;lia|].
intros s j Ls Ms Ds Is J.
rewrite w2n_n2w,N.mod_small in J by(change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Bounded j J)as(SlotRoom&key0&Mt0&K27).
destruct(Keyed j J)as(k0&Mk&Pk).
rewrite Mt0 in Mk;injection Mk as<-.
set(slot:=Ygr array(n2w j)8)in*.
assert(SlotOff:w2n slot=w2n array+8*j).
{ apply YhoW;change(dimword 64)with 18446744073709551616;change(w2n Yz)with 2952790016 in LimS;lia. }
assert(As:Ya s(strlit "al_addrs")array).
{ unfold Ya;rewrite(Ls(strlit "al_addrs")ltac:(discriminate)),Loc by discriminate;exact Aa. }
unfold P0 in Pk;change(w2n YG)with 2701132496 in Pk.
exists key0;split;[|split;[change(w2n(n2w 88:word 64))with 88;lia|lia]].
change(eval s(panLang.Load One(indexed_address(strlit "al_addrs")(strlit "i")8))=Some(ValWord key0)).
cbn[eval];rewrite(YuA s _ _ array(n2w j)8 As Is).
unfold mem_load;cbn[mem_load_f].
assert(Dom:pred_set.IN slot(memaddrs s)).
{ rewrite Ds,(proj2 M1).
unfold slot,Ygr;rewrite word_mul_n2w.
apply(Ydk9 array(j*8));[change(w2n YG)with 2701132496 in ArrLo;unfold sourceBase;lia|apply N.mod_mul;discriminate|change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in LimS;lia|exact Al]. }
assert(Wf:is_wf_shape(structs s)One=true)by reflexivity.
rewrite Wf;cbn[ValWord];fold slot.
destruct(classical_dec(pred_set.IN slot(memaddrs s)))as[_|No];[|contradiction].
assert(Mid:memory s slot=memory s1 slot).
{ apply Ms;unfold YB;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in ArrLo;lia. }
assert(Fr:memory a slot=memory t slot).
{ apply(Yho3 t stop te0 Yc9 Yc8 slot Mt Ht LimS Lay Tet ltac:(lia)ltac:(lia)ltac:(lia)Gt a PTA). }
rewrite Mid,(Older slot ltac:(lia)),Fr,Mt0;reflexivity.
Qed.
End QcFe.
Module QcFf.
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
Import QCE QN3 Qbu Qan Qcd Qae Qad QZ QoZ QSq QU QcFX QcFY QcFZ Qci Qbp Qam QHG SiteTracker Qeq Qkg QaN QQ Qaa QJ Qaf QY QN QoM Qjn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QcFc QcFd QFg QcFe QbXC QbXB Qb1r Q0N QaX QbWu QOb Qb20 QfE QG Qai Qab Qjn QZw QoI Qao Qmd Qc4 SiteTracker Qax Qdx Qfl QbWw QcG QaM QT Qcs QdA QEA.
Example count_pointer_slots:spine_slot YDl(strlit "te")YbxB=true/\
spine_slot(Yfd "al_keys")(strlit "tx")Yno=true/\
spine_slot Ylp(strlit "te")YuZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhoZ {F}(e u:state 64 F)te:mapped e ->Yo e te ->caller_path YDl Yno u Yeb e ->Ya u(strlit "te")te.
Proof.
intros M H Path;rewrite(proj2 after_edit_shape)in Path.
destruct(YPw YDl Yno u e(strlit "te")One(strlit "te_new") []YbxB eq_refl Path)as(pc&ls&rt&val&z& (vs&_&L&_) &Run&_&Tail).
assert(Fn:FLOOKUP Yh(strlit "te_new")=Some([],(Yi guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(QEA.new_environment_heap_prefix(set_locals ls(dec_clock e))z val(proj1 M)Run)as(h&Name& -> &_).
change(Yo e h)in Name;unfold Yo in H,Name;rewrite H in Name;injection Name as<-.
unfold Ya;rewrite(YxA _ _ _ _ _ _ Tail(proj1 count_pointer_slots)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yhoa {F}(start e a:state 64 F)lower tx te:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ysd Yn4 e ->Ysd Yhnt start ->reached QG.entry_call start Yeb e ->caller_path Ylp YjI a Yeb e ->lower<=clock a ->Ya e(strlit "tx")tx ->Yo e te ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->Yj e tx 0<>panSem.Word(n2w 4) ->
(forall u array,caller_path YDl Yno u Yeb e ->Yo u array ->exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->Ya a(strlit "te")te/\(forall mv,Yo a mv ->w2n te+200<=w2n mv) /\Yj a te 152=panSem.Word(n2w 0).
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Tag Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1&F2&Off&_&_&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&_).
destruct(YwK _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
destruct(YwK _ _ _ _ _ _ _ PU F2)as(t&PT&PA).
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(Yn _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YhoR _ _ _ t Yno u Off address_array_route PT)as Route.
destruct(Ybwp start u Yno M Base eq_refl Ru)as(array&Hu&_).
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(YhoT start u lower array M Base U P Ru Tu Hu)as(_&Limit).
destruct(Count u array PE Hu)as(n&Nal&Fit).
pose proof(YhoZ e u te Me Hte PE)as Teu.
destruct(YgPz start u array M Base Ru Hu)as(te' &Te' &Room).
unfold Ya in Te';rewrite Teu in Te';injection Te' as<-.
destruct(YbxA start e Yeb M Base eq_refl Re)as(h0&H0&_&Limit0&Al).
unfold Yo in Hte;rewrite Hte in H0;injection H0 as<-.
assert(Hlim:w2n te<=w2n Yz)by exact Limit0.
pose proof(YhoP e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(YhoV u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht&_&_&End&EndLim).
assert(Tet:Ya t(strlit "te")te)by(unfold Ya;rewrite(YxA _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_&TxS&TeS).
assert(Txt:Ya t(strlit "tx")tx).
{ unfold Ya;rewrite(YxA _ _ _ _ _ _ PT TxS),(YxA _ _ _ _ _ _ PE QbXC.environment_tx_slot);exact Tx. }
assert(Head:Yj t tx 0=Yj e tx 0).
{ unfold Yj;rewrite(proj1 WORD_ADD_0).
destruct Route as(q&b& [= <-] &Edge&Build).
destruct(Ybwm u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Mb.
rewrite(Yelg b t array tx Mb Arr ltac:(lia)Build),Mem.
exact(YgQi start e u tx te M Re PE Hte Old Hlim). }
pose proof(Yelv start e YuZ t M Base Re(Yn _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(YcM6 Yhnt guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold Ya;rewrite(YxA _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_&Closed&_).
assert(NoInit:forall q st args,reached YuZ t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaU _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
set(stop:=Yab array(n2w((n+1)*8)))in*.
assert(Ft:YjJ(Yky(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(Ynf YuZ t(w2n stop)(proj1 Mt)NoInit(Yfd "m")ExM Marks Pure Ft YjI a(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h&Hha&Lha&_).
unfold Yo in Ha;rewrite Ha in Hha;injection Hha as<-;lia. }
exact(YhoJ t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low Old ltac:(lia)ltac:(rewrite Head;exact Tag)Zero PA).
Qed.
End QcFf.
Module QcFg.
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
Import QG QJ QnD Qaa QU Qam Qvh QSq QN3 Qkg QaN QaX Qd9 QCH QqZ QbWt QhQ Qan QaM Qai Qau QaXP QbWw QbX6 Qg5 QQ QN QT Qav QY Q6m Qaj Qab Qae QZ QPL QpH.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import QcFT Q7X Q7M Q1S QcFU QbXC QcFM QbX4 QbX5 Q1c Q0N QFg QbWu QbXB QOb QGs QbWw QbXA QcFV Qcw Qax Qa4 QaM QPI QbW QcFK Qc5 Qix QfR Qbc Qaf Qad.
Local Example array_arena_exclusions:forallb(YaG YDl Yl4)(functions guestAst)=true/\
forallb(YaG YDl Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yhob {F}(start e u:state 64 F)hp array:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeb e ->caller_path YDl Yno u Yeb e ->Yo e hp ->Yo u array ->w2n hp+200<=w2n array.
Proof.
intros M B Re Path H A.
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YgPz start u array M B Ru A)as(te&Named&Order).
pose proof(YP _ _(proj1 M)_ _ Re)as Ce.
rewrite(proj2 after_edit_shape)in Path.
destruct(YPw YDl _ u e(strlit "te")One(strlit "te_new") []YbxB eq_refl Path)as(pc&ls&rt&rv&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "te_new")=Some([],(Yi guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj e _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(YbxD(set_locals ls(dec_clock e))z rv Ce Run)as(ptr&G& -> &_).
change(Yo e ptr)in G;unfold Yo in G;rewrite H in G;injection G as<-.
assert(Keep:spine_slot YDl(strlit "te")YbxB=true)by(vm_compute;reflexivity).
unfold Ya in Named;rewrite(YxA _ _ _ _ _ _ Tail Keep)in Named.
rewrite(YaS _ _ _)in Named;injection Named as<-;exact Order.
Qed.
Lemma Yhoc {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yno u ->lower<=clock u ->Y8 u.
Proof.
intros M B U P At Cut;destruct array_arena_exclusions as(A&I).
refine(YkO YDl start u Yno lower A I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem Yhod {F}(start pre e u:state 64 F)lower tx ts array:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yo pre ts ->reached QG.entry_call start Yeb e ->Ya e(strlit "tx")tx ->YcrS e tx ->Yhnk e tx ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory pre a) ->caller_path YDl Yno u Yeb e ->lower<=clock u ->Yo u array ->Ya u(strlit "tx")tx/\YgQZ u tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx) /\
exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\
(0<n ->exists records,Yj u tx 216=Word(n2w n) /\YR7 u tx records array array n).
Proof.
intros M B U P Input R Cut Named H Re Te Width Band Words Path Time A.
destruct(YhnX start pre lower tx M R Cut Input Named)as(_&Pre&Keys).
assert(Header:forall off,off<=216 ->Yj e tx off=Yj pre tx off).
{ intros off Bound;pose proof(proj1 Band)as High;unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt ts);lia);lia. }
assert(Ke:YgQZ e tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx)).
{ split;[exact Width|];intros q n Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q n Q N j J)as(key&K&Span);exists key;split;[|exact Span].
destruct(YgQa pre tx q n j Pre Q N J)as(h&f&st& (Hh&_) &_&Lo&Hi).
unfold Yo in Hh;rewrite H in Hh;injection Hh as<-;rewrite Words by lia;exact K. }
pose proof(Yn _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(Yhoc start u lower M B U P Ru Time)as(h&fp&sp&Ap&Ord).
unfold Yo in A;rewrite(proj1 Ap)in A;injection A as<-.
pose proof Width as(q&count&widths&_&_&_&_&_& (old&f&stack&Ptr&OrdE&Fit&_) &_).
assert(Old:w2n old<=w2n Yz)by exact(proj1(proj2 OrdE)).
pose proof(Yhob start e u old h M B Re Path(proj1 Ptr)(proj1 Ap))as Before.
destruct(Yhnn e u tx old h fp sp _ Ke(proj1 Ptr)Ap Ord ltac:(lia)
(fun a _ End=>YgQi start e u a old M Re Path(proj1 Ptr)End Old))as(Ku&_).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(YxA _ _ _ _ _ _ Path environment_tx_slot);exact Te).
split;[exact Tu|split;[exact Ku|]].
destruct(YgQW start u(proj1 M)Ru)as[Zero|(other&n&Name&Nal&Field)].
- exists 0;split;[exact Zero|split;[vm_compute;reflexivity|intros;lia]].
- unfold Ya in Name;rewrite Tu in Name;injection Name as<-.
exists(w2n n);rewrite n2w_w2n;split;[exact Nal|].
destruct(N.eq_dec(w2n n)0)as[->|Nonzero];[split;[vm_compute;reflexivity|intros;lia]|].
destruct(YgQY u tx n h(proj1 Ku)(proj1 Ap)Field ltac:(lia))as(records&Rows&Addr&Max&Bounds).
split;[change(dimword 64)with 18446744073709551616;lia|].
intros Pos;exists records;split;[exact Field|split;[exact Rows|split;[exact Addr|]]].
intros j J;assert(Cast:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt n);lia]).
split;[apply Bounds;lia|].
destruct(proj2 Ku records n Rows Field j J)as(key&K&Low&High).
exists key;split;[exact K|lia].
Qed.
End QcFg.
Module QcFh.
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
Import QG QJ QnD Qaa QU Qam Qvh QSq QN3 Qkg QaN QaX Qd9 QCH QqZ QbWt QhQ Qan QaM Qai Qau QaXP QbWw QbX6 Qg5 QQ QN QT Qav QY Q6m Qaj Qab Qae QZ QPL QpH.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import QcFT Q7X Q7M Q1S QcFU QbXC QcFM QbX4 QbX5 Q1c Q0N QFg QbWu QbXB QOb QGs QbWw QbXA QcFV Qcw Qax Qa4 QaM QPI QbW QcFK Qc5 Qix QfR Qbc Qaf Qad QcFg QcFe QcFX QRk Qjn Qaw4 QoZ Qbt.
Lemma Yhoe {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->locals t=locals s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Lemma Yhof input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->Ysd Yhnt(set_clock k s0).
Proof.
intros D;change(gl_map Yhnt(locals s0));rewrite(Yhoe _ _ _ D);apply YcLz.
Qed.
Definition Yhog {F}(s:state 64 F)(array:word 64):=exists be key,FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=Word key/\
w2n YG<=w2n key/\w2n key+27<=w2n array.
Theorem Yhoh {F}(start pre e a:state 64 F)lower tx ts:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yo pre ts ->reached QG.entry_call start Yeb e ->Ya e(strlit "tx")tx ->YcrS e tx ->Yhnk e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->caller_path Ylp YjI a Yeb e ->lower<=clock a ->forall u array,caller_path YDl Yno u Yeb e ->Yo u array ->Yhog u array ->YhoX u array/\YcrS u tx/\Ya u(strlit "tx")tx.
Proof.
intros M B U P Input At Cut Named H Re Te Width Band Words Path Time u array Ou Hp(be&key&Be&Key&Low&High).
destruct(YwK _ _ _ _ _ _ _ Path(proj1 lr_checks))as(other&Early&Tail).
pose proof(YY6 _ _ other u _ _ Early Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia).
destruct(Yhod start pre e u lower tx ts array M B U P Input At Cut Named H Re Te Width Band Words Ou Tu Hp)as(Name&K&n&Nal&Size&Rows).
split;[|exact(conj(proj1 K)Name)].
exists n,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact High|split;[exact Low|]]]]]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx,records;exact(conj Name(conj Data(conj Field(proj1 K)))).
Qed.
Theorem Yhoi input ctxt s0 k pre e a lower tx ts mv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yo pre ts ->reached QG.entry_call start Yeb e ->Ya e(strlit "tx")tx ->YgQZ e tx(fun key=>w2n YG<=w2n key) ->Yhnk e tx ts ->
(forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->caller_path Ylp YjI a Yeb e ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->
(forall u array,caller_path YDl Yno u Yeb e ->Yo u array ->Yhog u array) ->warming_anchor_inputs a.
Proof.
intros D start U P Input At Cut Named H Re Te Keys Band Words Path Time Ha Limit Beneficiary.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
assert(Inputs:forall u array,caller_path YDl Yno u Yeb e ->Yo u array ->YhoX u array).
{ intros u array Ou Hp;exact(proj1(Yhoh start pre e a lower tx ts M B U P Input
At Cut Named H Re Te(proj1 Keys)Band Words Path Time u array Ou Hp(Beneficiary u array Ou Hp))). }
destruct(YhoY start e a lower mv tx M B U P(Yhof input ctxt s0 k D)Re Path Time Ha Limit Te Keys Inputs)as(Rows&Count);exact(conj Count Rows).
Qed.
End QcFh.
Module QcFi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp QcFP QcFO QpE Qlo Qc2 QPI QbW Qmw QJP Qca QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcFB QcF8 Qcb QcFQ Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QHT QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR QcEa QcEZ Qcb.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation mark:=(Yfd "sender").
Local Abbreviation price:= (Yfd "price").
 
Lemma Yhoj {F}(en mid:state 64 F):evaluate(Qc2.fresh_tx_call,en)=(None,mid) ->clock mid<clock en.
Proof.
intros Fresh.
pose proof(YkH _ _ _ _ Fresh)as Positive.
destruct(YbE _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&val&z&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock z<clock en);lia.
Qed.
 
Theorem Yhok input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->Ya en(strlit "tx")decoded ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path price YfS p(Ydg false)m ->lower<=clock p ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->exists key ts log buf dir floor,let regions:=YmS(Yhni bs pl rows n bo arr ts log buf decoded)key in
Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n ts/\
Ycy bs pl rows n bo arr ts log buf regions p/\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor/\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(YmS(Ype bs pl rows n bo arr ts log buf)key)key/\
Ycy bs pl rows n bo arr ts log buf(YmS(Ype bs pl rows n bo arr ts log buf)key)p/\
Yo en ts/\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage/\YhJ ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycp _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhoj _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yexi start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)as(_&Inv&Word&Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YVn start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yai en(Ydg false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc2.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YekT start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old&Gap).
destruct(Y3h start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof(Yhnc start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc&key&Head&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&Words&La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _(Yhnf m bs pl rows n bo arr ts log buf _(Yhnh m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_&_&_&_&_&_&_&Span&_);lia) (Gap ts log buf G)))Ca)as(Fit&Q&L&C&RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(Yn _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct(Yhn7 start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(obj&recip&Dlo& (Obj&_) &_).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as<-.
destruct(YtW start en m lower M B Site U P Te Fresh)as(top&Htop&Tsm&_&_&_&FreshWords).
pose proof G as(h&_&_&H&_&_&_&Th&_&Gt&_);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah&_&_&Ha&_&_&_&AF&_).
unfold Yo in Heap,Ha;rewrite Heap in Ha;injection Ha as<-.
destruct Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")Yny Yai=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code(eq_refl:keeps_key(strlit "journal")Ydm Yai=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QcFi.
Module QcFj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU.
Import QcEK QcEy QcFR QcED QcFS Qb2u Qay QcFU QcFV QcFN QbX6 QcFT QgF QYj QPO QRc Qcj Q5D QcFP QcFO QpE Qlo QPI QJP QjR QcFB QcF8 Qcb QcFQ Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QHT QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR QcEa QcEZ Qcb QcFW QcFi.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Example environment_path_slots:first_before(Yfd "price")YeE(Ydg false)=Some YfS/\
spine_slot YeE(strlit "tx")(Ydg false)=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem Yhol input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->Yhnp e bs pl rows n bo arr/\Yo0 e bs bo arr/\
(forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->w2n(YE bs)+52<=w2n a ->memory e a=memory en a) /\
YTC e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\
Yo en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
YgQZ e decoded(fun key=>w2n YG<=w2n key) /\Yhnk e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycp _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhoj _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhn7 start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YwK(Yfd "price")YeE _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhok input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydg false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcE4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc4 Yh2 _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhnj input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage
D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Yc6 bo arr) ->YmS(Yhni bs pl rows n bo arr ts log buf decoded)key b len)by(intros b len I;left;right;exact I).
assert(Gap:YGO e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhnq e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(Yhnd e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Yc6 bo arr)a(Range _ _(conj eq_refl eq_refl))ltac:(unfold YB,Yc6;lia)Lo After).
apply PriceWords;lia. }
unfold Yo in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(YxA _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbE _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))ltac:(unfold YB;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yhno start e lower M B U P(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)as(next&ef&esp&Ep&Eo).
unfold Yo in H;rewrite(proj1 Ep)in H;injection H as<-.
exact(Yhnn en e decoded hp next ef esp _(YhnZ start en lower decoded M At Te Input Named)
(proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
Theorem Yhom input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->YTC e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\
Yo en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\
(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\
YgQZ e decoded(fun key=>w2n YG<=w2n key) /\Yhnk e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
exact(proj2(proj2(proj2(Yhol input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)))).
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
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import Qkj QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbu Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw Qw1 Q1s QHT Qa4 QED QdJ Qbr QeD QbN QaB QYt Qb1j.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
End Pipeline.
End QcFk.
Module QcFl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import Qkj QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbu Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw Qw1 Q1s QHT Qa4 QED QdJ Qbr QeD QbN QaB QYt Qb1k Qb1j.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
End Pipeline.
End QcFl.
Module QcFm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Import QW4 Qi9 QeD Qag ProtectedGlobal Qbt QwI QiB Qem Qaw.
Import extra.
Import Qkj QGG Q2s Qah QQ Qao Qbe QcD QG QL6 QA0 Qbu Qbn QagL.
Import QpD Qwa Qco QbL Qfl QfE QaS QaU QZ Qb1i QUI Qcd Qan QAt Qagf QPw Qw1 Q1s QHT Qa4 QED QdJ Qbr QeD QbN QaB QYt Qb1j QcFl QXD QF5 QCm QSt Qb1k Qb1l.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
End Pipeline.
End QcFm.
Module QcFn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax.
Open Scope N_scope.
Local Opaque Yh guestAst.
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation Yh9:=(Yi guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yz).
Import Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QjF Qcf Qbp Qdq Qw1 Qlo Qb38 QSM.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(YkJ bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeaT bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s/\Yo0 s bs bo arr).
Variables guard entry_facts entry_interval:state 64 F->Prop.
Local Abbreviation cell s:=(Yj s bo 24).
End Stages.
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
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QaV5 QaTi QfW Qg5 Qc5.
Import asm.
Import lemmas.
Import Qa1 QbC QoO QWI QaXG QaXK QdP Qaa QEU QfW QaV5 QZ.
Theorem Yhon {F}(s t:state 64 F)arr n pl hp fp sp rv:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->w2n arr+16*n<=w2n hp ->Y9J s arr n pl ->evaluate(Ynh,s)=(Some(panSem.Return rv),t) ->Y9J t arr n pl/\exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(Ycrl s t hp fp sp rv a M Ptr Ord Low Run)as(endp&_&_&_&Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p&l&P&L&R);exists p,l;unfold YpY in*;rewrite !Keep by(rewrite Yq by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(Ycrl s t hp fp sp rv(n2w 0)M Ptr Ord ltac:(change(8<=w2n hp);lia)Run)as(next&P&O&Fit&_);exists next;auto.
Qed.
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
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QaV5 QaTi QfW Qg5 Qc5.
Import asm.
Import lemmas.
Import Qa1 QbC QoO QWI QaXG QaXK QdP Qaa QEU QfW QaV5 QZ QcFo QPI Qah QaE Qat.
Lemma Yhoo {F}(s t:state 64 F)arr n pl:Yy t=Yy s ->Yewm s arr n pl ->Yewm t arr n pl.
Proof.
intros E(Rows&hp&H& (h&fp&sp&Ptr&Ord) &Pl&Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold Y9J in*;rewrite Mem;exact Rows|exists hp;split;[unfold Yo;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold YaK;rewrite Gl;exact Ptr|exact Ord]|auto].
Qed.
End QcFp.
Module QcFq.
Import Qan Qbw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw.
Open Scope N_scope.
Import QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QbT QdS QcX QaB QgY QaXI QaXJ Qcf Qd9 Qbp QgX QaXU QaXK QaIx Qa0 QcV QaN Qe8 Qah QcD QaX Qa4 QU Qc5 Qa2 QaZ Q7Z QaXW Qcd QaXV Qhi QbI Qab QbH.
Import extra.
Import Qag Qa7 Qm2 Qaa ProtectedGlobal Qg7 QcE.
Import Qai Qaj Qb1T QaV5.
Import SourceSemantics.
Import Qb1Y QaXJ QaG Qg4 QaX5 Qb1Z QMC Qai QyB Qkp Qpw QjL QaXH QaZ8 Qav QhP Qhp QaXz QaP Qgz QaL Qdd Qbc QjR QdQ Qmr Qb5c Qc2 Qaf Qfj Qaa QkR Qgo Qdw Qb2 Qex Qdp Qbz QWI QtE Qagk Qcw Qbi Qax QcG Qc4 QbL Qkr Qbj QaV.
Local Example loop_after_output:
(forallb(cut_entry Yh2 Y7H Yvc)(functions guestAst)=true/\
Yfc Yh2 Y7H Yvc QG.entry_call=true/\
Yfc Yh2 Y7H Yvc Yek=false/\
forallb(YaG Y7H QcG.writer_family)(functions guestAst)=true/\
excludes_site Y7H QcG.writer_family YtE=true/\
forallb(YaG Y7H YOx)(functions guestAst)=true/\excludes_site Y7H YOx Yp7=true/\
Y7H Yas=false/\Y7H(Seq Yp7 Ysj)=false/\Y7H Yek=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhop input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yek head ->lower<=clock head ->exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\
w2n bs+80<=w2n bo/\w2n bo+88<=w2n hp/\Yo head hp/\Y8 head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
destruct(YSy _ _ start head lower loop_after_output M B U P At Cut)as(bo&out&Bo&Out&H&Path).
destruct(YdXM input ctxt s0 k out bo D M Out H)as(bs&Before&Stable).
destruct(YdKD _ _ start head lower loop_after_output M B U P At Cut)as(bo' &hp&E&Hp&Gap&Limit).
rewrite Bo in E;injection E as<-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(YkO Y7H start head Yek lower);try eassumption;try reflexivity.
Qed.
End QcFq.
Module QcFr.
Import Qan Qbw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QaX QbC QdP QaM Qa1 QDX Qdf Qmw.
Open Scope N_scope.
Import QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QbT QdS QcX QaB QgY QaXI QaXJ Qcf Qd9 Qbp QgX QaXU QaXK QaIx Qa0 QcV QaN Qe8 Qah QcD QaX Qa4 QU Qc5 Qa2 QaZ Q7Z QaXW Qcd QaXV Qhi QbI Qab QbH.
Import extra.
Import Qag Qa7 Qm2 Qaa ProtectedGlobal Qg7 QcE.
Import Qai Qaj Qb1T QaV5.
Import SourceSemantics.
Import Qb1Y QaXJ QaG Qg4 QaX5 Qb1Z QMC Qcw Qai QyB Qkp Qpw QjL QaXH QaZ8 Qav QhP Qhp QaXz QaP Qgz QaL Qdd Qbc Qbz QjR QdQ Qmr Qb5c Qdp Qc2 Qaf Qfj Qaa QkR Qb5d QBL Qb5e Qdw Qb2 Qex Qfx QeS Qb5g QPI Qb5h Qb5i.
Theorem Yhoq input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Yewn t ->Yewh start lower ->exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\Yews start arr(w2n count)pl/\Ya t(strlit "pl")pl/\
Yj t pl 32=Word arr/\Ya t(strlit "ntx")count/\Yewm t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YeG _ _ _ _ _ _ transaction_pointer_from_history(proj1 M)Root)as(s&Visit&Path).
destruct(Yewl input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Path));lia)Visit Calls)as(pl&bs&n&Pl&Ntx&Front&Small&Block&Floor&Count&Rows).
destruct(Yewd start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' &N' &C' &R&hp&Ptr&Low&High).
pose proof R as(Room&arr&cnt&A&L&Bound&Order&Size&Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(Yal _ _(proj1 Qm2.block_pointer_after_init)YhQ s _ t(YP _ _(proj1 M)_ _ Visit)eq_refl(YdJ _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0078.Qb5i.Yewr start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End QcFr.
Module QcFs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QaV5 QaTi QfW Qg5 Qc5.
Import asm.
Import lemmas.
Import Qa1 QbC QoO QWI QaXG QaXK QdP Qaa QEU QfW QaV5 QZ QcFo QPI Qah QaE Qat QcFp.
Theorem Yhor {F}(start s t:state 64 F)arr n pl:mapped start ->reached QG.entry_call start YdB s ->evaluate(YdB,s)=(None,t) ->Yewm s arr n pl ->
(forall en z ret,reached YdB s Yai en ->evaluate(Yai,en)=(Some(panSem.Return ret),z) ->Yewm en arr n pl ->Y9J z arr n pl) ->Y9J t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaL YI YdB s)as(k&Work).
destruct(Yahd s t k(proj1 Ms)Run Work)as(d&dz&en&z&tx&ret&dc&pc&D&_&_&Dom&Code&Begin&Mid&End&Exec&_&_&Visit&_).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold Y9J;rewrite Same;fold(Y9J z arr n pl).
apply(Process en z ret Visit Exec), (Yhoo dz en _ _ _ Mid).
destruct(Yhoo s d arr n pl Begin Inp)as(Rows&h&Hp& (hp&fp&sp&Ptr&Ord) &Below&Fit).
unfold Yo in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(Yhon d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After&next&P&O&Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
Qed.
End QcFs.
Module QcFt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QaV5 QaTi QfW Qg5 Qc5.
Import asm.
Import lemmas.
Import Qa1 QbC QoO QWI QaXG QaXK QdP Qaa QPI QaM Qb5i Qb5g QcFp QaV Qb5h Qbz Qav Qai Qaj QaTi.
Import SourceSemantics.
Import QcFq QcFr QcFs Qag Qm2 ProtectedGlobal.
Import Qb5d QbT QZ QaP Qan Qgo Qb5k QhQ QdX.
Local Lemma timed_pointer_block input ctxt s0 k init lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Seq Yek Yfu)init ->lower<=clock init ->Yewh start lower ->exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\YhA start pl/\Ybc start pl/\Yews start arr(w2n count)pl/\Ya init(strlit "ptxs")arr/\Ya init(strlit "ntx")count/\Yewm init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeG _ _ _ _ _ _ transaction_pointer_path C Visit)as(s&At&Path).
destruct(Yhoq input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Path));lia)At Calls)as(pl&arr&count&bs&Bs&PlFit&Size&Order&Track&Pl&Cell&Num&Table).
assert(Time:lower<=clock s)by(pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Path));lia).
pose proof(Yeww input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(Yewx input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p&mid& [= <-] &E1&q&last& [= <-] &E2&_& <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v|- _=>assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);pose proof(YcgE s _ _ _ _ Addr Cell Read)as ->end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Import QcF5.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len+8<=w2n bs.
End QcFt.
Module QcFu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw.
Import extra.
Import QaV5 QaTi QfW Qg5 Qc5.
Import asm.
Import lemmas.
Import QaM QcF7 QcF5 QPI QVE QcF8 QcF9 Qan.
Import QcFA.
Theorem Yhos {F}(start en:state 64 F)lower(bs tx:word 64):mapped start ->reached QG.entry_call start Yai en ->lower<=clock en ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\
forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len<=w2n bs) ->Ya en(strlit "tx")tx ->exists key,Yj en tx 152=panSem.Word key/\
(key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs) /\
forall hp,Yo en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(Ycqf start en M R)as(u&At&Edge&G&Mem&_).
pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
destruct(Yhmz start u M At(fun iter Site To=>proj1(Input iter ltac:(pose proof(YaE _ _ _ _ To);lia)Site)))as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&K&Low&top&fp&sp&Ptr&Ord&Fit).
pose proof(Yhn2 u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Local.
unfold Ya in Named,Local;rewrite Named in Local;injection Local as<-.
destruct(Input iter ltac:(pose proof(YaE _ _ _ _ To);lia)Site)as(Bd&Hi).
pose proof(Yhn3 iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold Yj in*;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold Yo in H;rewrite G,(proj1 Ptr)in H;injection H as<-;exact Fit.
Qed.
End QcFu.
Module QcFv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca.
Import alignment.
Import QpE Qon Qd7 QaS QcFA QcF8 QPI Qan QcFB QcFt QcFu QcF5 QaV5 QZ.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Yga first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YD QG.entry_call start lower.
Hypothesis P:YC QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Theorem Yhot en(e:state 64 F)tx ts:
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\iteration_descriptor_ceiling iter) ->reached QG.entry_call start Yai en ->lower<=clock en ->Ya en(strlit "tx")tx ->Yo en ts ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->exists key,Yj e tx 152=panSem.Word key/\
(key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd&Ceiling);split;[exact Bd|].
destruct(Yhn6 start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_& [_ Catalog] &_).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(Yhos start en lower bs tx M At Cut Span Named)as(key&Cell&Range&Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold Yj in*;rewrite Keep;[exact Cell| |];rewrite Yq by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End QcFv.
Module QcFw.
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
Import QaB QbXI QbWe Qgo Qag Qbz Qav QJi QGe QbWl Qan Qaj QaM Qa7 QaD QbXG QQ Qab Qai QJ Qqt Qaa QG Qbv Qae Qam.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yh guestAst.
Import QoO QIL.
Theorem Yhou input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai en ->lower<=clock en ->exists be bo key,(Yey6 start lower ->YgQp start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YG<=w2n key/\w2n key+27<=w2n bo/\
w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yai en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct(YIm start en M En)as(initial&head&ordinal&ls&rv&last&Init&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Te.
destruct(YgQo input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdJ _ _ _ _ _ Route)as ToInit;pose proof(YaE _ _ _ _ ToInit)as Ti.
destruct(YXx start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tb.
destruct(YXN input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&Digit&Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
assert(KeepAt:forall key allowed q t,forallb(Qag.entry_ok key allowed)(functions guestAst)=true ->keeps_key key allowed Yoc=true ->reached YkM b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yal _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(Yn _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached YkM b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yal _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Yny YkM=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached YkM b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Yny YkM=true)R));exact BoB. }
assert(ToEnF:reached YkM b Yai en)by exact(Yn _ _ _ _ _ _ ToInit ToEn).
destruct(YgPd input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)as(st&raw&env&hdr&_&_&_&_&EnvName&RawKey&Floor&KeyEnd&cap&Top&Limit&_).
rewrite Be in EnvName;injection EnvName as<-. unfold Yo in Hp;rewrite Hp in Top;injection Top as<-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(Yey9 input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier&Init2&_&_&Words).
assert(earlier=initial)by(exact(Yexw start earlier initial M Init2 Init));subst earlier.
 
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru(KeepBe _ _ R)Run Cv).
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydm Yoc=true)R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc))))bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }
now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(Yn _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_&_&_&Skey&Jr&Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydm Yoc=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key Ydm Yoc=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")Ydm Yoc=true)R)in N;exact(Jr log N).
Qed.
End QcFw.
Module QcFx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaux Qez QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ Qar.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qb1 Qbs Qcm Qbq Qas QaI QaW Qa9 Qbd Qae Qfh Qa3 Qaq Qdc Qgg Qc6 Qf0 Qcq QT QU QJ Qoy QQ QY QaQ Qaj Qab Qa4 Qak Qad QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qb7 QeS Qev Qf0 QaD QGa Qar Qbs Qa9 Qas Qaz QaI Qfp Qh3 Qaq Qb3 Qad.
Import alignment.
Import QFl Qb61 QbIl Qc6 QaI Qb1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition Yhov {F}(s:state 64 F)bs pl rows count bo arr tx log buf:=forall hp old fresh,Yo s hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s hp(Ydo(Ybq bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->forall item,List.In item(old++fresh) ->Yaw(Yexj bs bo)item.
 
Theorem Yhow {F}(s:state 64 F)bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):Ycy bs pl rows count bo arr tx log buf regions s ->Yhov s bs pl rows count bo arr tx log buf ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->Ycy bs pl rows count bo arr tx log buf(fun b n=>regions b n \/Yexj bs bo b n)s.
Proof.
intros(Active&Ext&Apart)Gap Lo Room.
pose proof Active as(hp&old&fresh&H&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:Ydo(Ybq bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)by(unfold Ydo,Ybq,journal_output_regions,YKw;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.
 
End QcFx.
Module QcFy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QcFP QcFO QpE Qlo Qc2 QPI QbW Qmw QJP Qca QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcFB QcF8 Qcb QcFQ.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaux Qez QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ Qar.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qb1 Qbs Qcm Qbq Qas QaI QaW Qa9 Qbd Qae Qfh Qa3 Qaq Qdc Qgg Qc6 Qf0 Qcq QT QU QJ Qoy QQ QY QaQ Qaj Qab Qa4 Qak Qad QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qb7 QeS Qev Qf0 QaD QGa Qar Qbs Qa9 Qas Qaz QaI Qfp Qh3 Qaq Qb3 Qad.
Import alignment.
Import QFl QbIl Qc6 QaI Qb1 QcFR QSM QcFx Qb61 Qlo QoY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation mark:=(Yfd "sender").
Local Abbreviation price:= (Yfd "price").
 
Theorem Yhox {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc2.fresh_tx_call pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,m) ->YbR pre bo arr pl rows n bs c ->YjT pre bs bo ->w2n(YE bs)<=w2n bo ->w2n bo<=w2n arr ->forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yhov m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(YekS start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr&Bound&Bind&Ready&Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold YV;left;lia.
Qed.
 
End QcFy.
Module QcFz.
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
Import QbT Qkg Qez QU Qav QFg Qan Qaj QaM QaD QaN QQ QFl Q9D QcEK QcED Q3D QRc Qb2f QTe QFo Qai QJ Qac QcEy Qaa Qaq QbXD QG Qaz Qam.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yh guestAst.
Theorem Yhoy input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage(reg:word 64->N->Prop):let small:=YmS(Ype bs pl rows n bo arr ts log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YfS p ->caller_path YeE Yeb e YfS p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key ->
(forall b len,reg b len ->w2n bs<=w2n b) ->
(w2n bs<=w2n(YE bs) ->reg(YE bs)64) ->query_owned reg key ->Ycy bs pl rows n bo arr ts log buf reg p ->query_owned small key ->Ycy bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->YhJ ts storage p ->Ycy bs pl rows n bo arr ts log buf reg e/\
forall b len a,reg b len ->YB b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YJ<=w2n a) ->w2n(YE bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yenb input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:Ycy bs pl rows n bo arr ts log buf reg en)by(change(Ycy bs pl rows n bo arr ts log buf reg(Yl en));rewrite InFrame;exact L).
assert(Lse:Ycy bs pl rows n bo arr ts log buf small en)by(change(Ycy bs pl rows n bo arr ts log buf small(Yl en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(Yhmf input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB
ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:YhJ ts storage en)by(change(YhJ ts storage(Yl en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB
ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:Ycy bs pl rows n bo arr ts log buf reg bound)by(change(Ycy bs pl rows n bo arr ts log buf reg(Yl bound));rewrite OutFrame;exact Lz).
assert(Eb:YhJ ts storage bound)by(change(YhJ ts storage(Yl bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(Yenc input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root YfS p)Edge)Seen)as Rq.
destruct(YW0 start p lower bo M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Out Site)ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root YfS p))as(J0&_);rewrite J in J0;injection J0 as<-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->YB b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YJ<=w2n a) ->memory v a=memory q a).
destruct(ordinary_edits_regions watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg
D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High
ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;rewrite(Keep _ _ a Reg A ltac:(destruct Outside;lia));exact(W _ _ _ Reg A Lo Outside))ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(Keep a Lo);exact(W _ _ _ Reg A Lo Outside))
(conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb)))ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside Hi.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(Yl bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcFz.
Module QRx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QpE QcFw QcFy QcFz QcFh QGe QbXI QSM QpT Qa4 QbXC QRc QcFR QcFB QcFW Q3D Qb61 Qc2 QcE4 QJ Qaf QG QU QN QT Qcb QQ Qab Qaa Qaj Qav QFg QN3 QaN Qkg Qgo Qaz QgJ Qaq Qob Q0N Qsv QbXF Qao Qad Qae QnD Qam Qai Qan QaF QbW QbXB QcFv Qb7 QaD Qb1 QaM QPI QbXH QcP Qbi QbT QaT Q5D.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example price_before_environment:first_before(Yfd "price")YeE(Ydg false)=Some YfS.
Proof. vm_compute;reflexivity. Qed.
Import QcEV QgF Qas QFl Qcj QoY.
Import List.
Lemma Yhoz {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:Ycy bs pl rows n bo arr ts log buf reg s ->Yuq s bs(fun xs=>forall r,List.In r xs ->Yaw reg r).
Proof.
intros((h&old&fresh&Ptr&A&Cap&Bs&Ts&B&T&Bl&Tr&ND&Gr&Bounds) &Fit&Apart)hp xs Bind Ready.
assert(Eq:xs=old).
{ apply(YuK s hp h bs _ xs old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst xs;intros r I;exact(Apart h old fresh Ptr Bl Tr Gr r(in_or_app _ _ _(or_introl I))).
Qed.
Definition Yhp0 {F}(s:state 64 F)(bs bo:word 64):=forall env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) ->let a:=(env+n2w 32)%w in w2n a+8<=w2n bo/\w2n(YE bs)+64<=w2n a/\
forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n a.
End QRx.
Module QcG0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU.
Import QcEK QcEy QcFR QcED QcFS Qb2u Qay QcFU QcFV QcFN QbX6 QcFT QcFW QcFA QcFf QcFh QcFe QcFg QcFX QbXB QoI QoZ Qjn Qaw4 QgF QYj QPO QRc Qcj Q5D QcFP QcFO QpE Qlo QPI QJP QjR QcFB QcF8 Qcb QcFQ Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QHT QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR QcEa QcEZ Qcb QcFW QcFi QcFj.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Theorem Yhp1 input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->forall decoded,Ya e(strlit "tx")decoded ->Yj e decoded 152=Word(n2w 0) ->Yj e decoded 0<>Word(n2w 4).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code decoded Name Zero Tag.
destruct(Yhom input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as(_&tx&top&FirstName&Local&_&_&Keep&_&Size&_).
unfold Ya in Name,Local;rewrite Name in Local;injection Local as<-.
assert(F0:w2n(decoded+n2w 0)%w=w2n decoded+0)by(apply Yq;pose proof(w2n_lt top);lia).
assert(F152:w2n(decoded+n2w 152)%w=w2n decoded+152)by(apply Yq;pose proof(w2n_lt top);lia).
unfold Yj in Zero,Tag;rewrite Keep in Zero,Tag by lia.
refine(Yhn5 start en lower decoded _ At _ Input FirstName Zero Tag).
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
- pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia.
Qed.
Theorem Yhp2 input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->caller_path Ylp YjI a Yeb e ->lower<=clock a ->
(forall decoded,Ya e(strlit "tx")decoded ->Yj e decoded 152=Word(n2w 0)) ->exists te,Yo e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\(forall mv,Yo a mv ->w2n te+200<=w2n mv) /\Yj a te 152=Word(n2w 0).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta Null.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as B.
assert(Rm:reached QG.entry_call start(Ydg false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(Yhom input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as((tx&key&te&Tx&_&Floor&Hp&Room&_)&decoded&top&Named&Te&Htop&_&Words&Keys&Band).
unfold Ya in Te;rewrite Tx in Te;injection Te as<-.
assert(Different:Yj e tx 0<>panSem.Word(n2w 4)).
{ exact(Yhp1 input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code tx Tx(Null tx Tx)). }
assert(Gs:Ysd Yn4 start)by(change(gl_map Yn4(locals s0));rewrite(Yhoe _ _ _ D);apply YcLz).
pose proof(proj1(YcM6 Yn4 guest_sizes_good QG.entry_call start Yeb e(proj1 M)eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(Yhoa start e a lower tx te M B U P Ge(Yhof input ctxt s0 k D)Re Way Ta Tx Hp Floor ltac:(lia)Different).
intros u array Ou H;destruct(YwK _ _ _ _ _ _ _ Way(proj1 lr_checks))as(u' &First&Rest).
pose proof(YY6 _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(Yhod start en e u lower tx top array M B U P Input At ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Named Htop Re Tx(proj1 Keys)Band Words Ou Tu H)as(_&_&naddr&Naddr&Size&_);exists naddr;auto.
Qed.
End QcG0.
Module QSS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c QFg Qc5 Q9D QuU Qb2f Qgo Qbi QaT Qax Qkh Qca Qa4 QcE4 QcEO Q8J QTe Qag QeH Qa7 Qc2 QnD QN3 Qb2N QiB QcEQ QcER Qob Qb7 QcES Qw1 QHT Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QRc QSq QcET Qb2u QcFW QpE QcFB QcFN QPI QJP Qmw QbW QbX6 QcFT.
Import QIL QcFk QcFm QcFl QXD Qcb Qb38 QcFn QHr QcFt QcFv QcEV QoY QSM QRx QcEW.
Definition Yhp3 {F}(start site:state 64 F)bo arr pl rows n bs c:=YNj start site bo arr pl rows n bs c(YE bs) /\Yhp0 site bs bo.
End QSS.
Module QcG1.
Import Qtn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QP9 QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QcEQ QcER QcES Qw1 QHT QBT QBL Qff Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QRc QcET Qb2u QPO QFE QHr QeE QaD QcEU QoY QcEV QcEW Qmi QcEY QM4 QaR QFl QFo QsG QsO Qd8 Qdh Qfd Qog Qgn Qgc Qcz Qan QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz QZ QaH Qcy QaP.
Import QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qc2 Qam QaV QbJ QaB QnD QcEQ QHT.
Import Qb2R QcEg QcEh Qb2T QcEr Qb2W QcED QcEa QcEZ QRk Q3C QtD QgN Qb1 Qar Qez Qan Qae Qdq QG QJ Qa4 Qbr QeD Qaa Qau QaM Qai QbP QU QN QT QQ Qaj Qaf Qab QeE QP9 QFg Qjn Qb2u Qad Qtn QgF Qc0 QaA Qmi QY QM4 QHr QFE QcEs QcEt QcEu QcEv QiK QiB Qca Qcq.
Import words.
Import asm.
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf QeD Qao QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB QbW Qmw QaX Qbw QJP QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM Qai QMX Qlo Qw1 QiB QoY QTk Qca QcEw QcEx Q6u QpE QcEa.
Open Scope N_scope.
 
Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Yga first bo arr pl rows n bs ws u ->Yga first bo arr pl rows n bs ws v) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->
(forall pre mid e,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->Yhlz e bs pl rows n bo arr bo/\YTC e/\Yg5T e bs/\Yhm1 e lower) ->forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->YNj start sc bo arr pl rows n bs ws bo/\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n arr+128) /\
(forall msg,Ya sc(strlit "m")msg ->YbW sc msg 152/\YbW sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yh9l start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(Yexi start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YVn start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia)
(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name
Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(Yhme en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
Qed.
End QcG1.
Module QcG2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU.
Import QcEK QcEy QcFR QcED QcFS Qb2u Qay QcFU QcFV QcFN QbX6 QcFT QcFW QcFA QcFf QcFh QcFe QcFg QcFX QbXB QoI QoZ Qjn Qaw4 QgF QYj QPO QRc Qcj Q5D QcFP QcFO QpE Qlo QPI QJP QjR QcFB QcF8 Qcb QcFQ Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QHT QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR QcEa QcEZ.
Import QcEQ QcER Qob Qb7 QcES Qw1 QHT Qbr QeD QBT QBL Qff Qdp Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QRc QSq QcET Qb2u QcFW QpE QcFB QcFN QPI QJP Qmw QbW QbX6 QcFT QIL QcFk QcFm QcFl QXD Qcb Qb38 QcFn QHr QcFt QcFv QcEV QoY QSM QRx QcEW QcG0 QcFj QSS QcFi.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Theorem Yhp4 input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\iteration_descriptor_ceiling iter) ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->forall en m e,reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path YeE Yeb e(Ydg false)m ->lower<=clock e ->Yhnp e bs pl rows n bo arr/\YTC e/\Yg5T e bs/\Yhm1 e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter)by(intros iter T0 R0;exact(proj1(Spans iter T0 R0))).
destruct(Yhol input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as(Gap&RowsE&Kept&RecipientSeed&tx&ts&Name&Ne&H&Ts&Keep&_).
destruct(Ycp _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhoj _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Yhot start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Body en e tx ts(fun iter Time0 At0=>Spans iter ltac:(lia)At0)At Earlier Name H Keep)as(key&Cell&Range).
split;[exact Gap|split;[exact RecipientSeed|split;[exists tx,key;auto|]]].
intro a;exact(Yhp2 input ctxt s0 k first en m e a lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code).
Qed.
End QcG2.
Module QMu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qane Qu7.
Theorem Yhp5 input ctxt s0 k b sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\
w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start At Body Cut U P;pose proof(Yn _ _ _ _ _ _ At Body)as Sys.
destruct(YeHE input ctxt s0 k sys lower D Sys Cut U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YfH start b b'(proj1 M)At At')as<-.
destruct(Ydv5 input ctxt s0 k sys lower D Sys Cut U P)as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(YfH start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(Yn _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(YmG input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YE bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(YyU first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows/\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QMu.
Module QTZ.
Import Qac Qbp QaN.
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
Import Qbz Qxt QbXE Qb2M Qd9 Qag QoO Qqt QbW QaX QG QQ QN QT QJ QaM Qai Qab Qgo Qaa Qah Qa4.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qdw Qdp Qex QRv Qaf QcD.
Definition Yhp6(p:prog 64):=Yexq p&&negb(Yexp p).
Fixpoint history_tail_check(p:prog 64):bool:=if YlS p then true else match p with|Dec _ _ _ q=>history_tail_check q|Seq a b=>(YlJ no_reads a||Yhp6 a) &&history_tail_check b|_=>false end.
Example history_tail_checked:history_tail_check YhQ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhp7 {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop):
(forall a b,Yy a=Yy b ->P a ->P b) ->
(forall a u v,Yhp6 a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->caller_path YlS target fin p s ->history_tail_check p=true ->code s=Yh ->reached root start p s ->clock fin<=clock s/\(P s ->P fin).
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
+eapply Same;[symmetry;exact(Yf7 _(@Yhb F)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Theorem Yhp8 input ctxt s0 k initial lower bo off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Seq Yek Yfu)initial ->lower<=clock initial ->off+8<=88 ->exists b bret h hret,reached QG.entry_call start YkM b/\
follows_route Yexm YkM b(Seq Yek Yfu)initial/\
evaluate(Yj8,b)=(None,bret) /\reached YkM b Yjs h/\
Yl h=Yl bret/\clock h<=clock bret/\evaluate(Ygx,h)=(None,hret) /\clock initial<=clock hret/\
(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->memory initial(bo+n2w off)%w=memory hret(bo+n2w off)%w).
Proof.
intros D start M B U P Site Time Small.
destruct(YLt start initial M Site)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YtK _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path YlS(Seq Yek Yfu)initial(Seq Yj8 YoZ)b)in Way.
destruct(YxT YlS _ initial b Yj8 YoZ eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_declaration YlS _ initial bret(strlit "lasth")One YcvQ(Seq YDp Yjs)eq_refl Next)as(val&Arg&Valid&More).
destruct(YxT YlS _ initial _ YDp Yjs eq_refl More)as(h&Hash&History).
change(caller_path YlS(Seq Yek Yfu)initial(Seq Ygx YhQ)h)in History.
destruct(YxT YlS _ initial h Ygx YhQ eq_refl History)as(hret&Run&Tail).
assert(Rb:reached YkM b YoZ bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached YkM b Yjs h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached YkM b YhQ hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
assert(Cut:clock initial<=clock hret)by(exact(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
exists b,bret,h,hret;split;[exact At|split;[exact Path|split;[exact Beacon|split;[exact Rh|split;[|split;[|split;[exact Run|split;[exact Cut|]]]]]]]].
- exact(YCt(fun x:state 64 HostMemory.HostMemory=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)C)Hash).
- exact(evaluate_clock _ _ _ _ Hash).
- intros Bo;set(addr:=(bo+n2w off)%w).
assert(Same:forall(s t:state 64 HostMemory.HostMemory),Yy s=Yy t ->memory s addr=memory hret addr ->memory t addr=memory hret addr).
{ intros s t E Old;rewrite<-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(Yhp7 _ b initial _ _ _(fun s=>memory s addr=memory hret addr)Same _ Tail history_tail_checked(YP _ _ C _ _ Rt)Rt)eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite<-Old;apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yny YkM=true)R));exact Bo).
pose proof(Yn _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(Yexr p Class)as[->|[->|Bad]];[| |congruence].
+eapply Yemz;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
+exact(YgQl input ctxt s0 k s t lower bo off D M B U P Visit ltac:(lia)Name Small Step).
Qed.
End QTZ.
Module QcG3.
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
Import Qiz Qmh Qcg QbG Qav QdM QaK Qba FrameIterationWork.
Import Qrk Qh4 Qa1 Qbx QKF QkD QMs Qk1 QOq Qqn Qce Qcw Qau QtU Qno QcM Qw3 Qg2 QgE QdZ Qbl QPW QbC QaL QNz Qat QaE QnZ Qgx Qui Qah Qeg Qay QJm Qw2 QdN Qbn Qbe QcD Q1t QaM Qbu Qil QbNv QU.
Import Qp7 Qgw Qmv QaG QZ QaU QbD QaF SiteTracker QbS Qaa QLN Qut QcZ.
Import Qxv QR7 QMi QgI Qag Qcc QbX Qci QlO QgP Qam Q1j QzQ Qd2 QQ1 QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7 QkT Qj4 QoB Qj8 Qc7.
Import Base.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Import extra.
Import QQd Q4w Qbg Qer QdF Qw7 QZs Q2D QXw QNZ QNJ QcR QbX QtK QqG QCM QKd Qa5 Qav.
Import QmZ Qej QXI Qq1 QdT QbDU QbAX QbAU QxV Qd5 QjM QvF Qfb Qm8 Qdu Qax QjG QbAW Qai Qc8 Qb4 Qq5 Qc7 Qct Qac QbS.
Import QjA SiteTracker.
Import Q6g Q1j QYG Qw2 QjW QZ Qj8 QaF QQ QlO Qd2 QbD QcA QaG QaV Qat QdN Qbu Qah QdG QW1 QG QJ Qaf QN QT Qao Qaa QaU Qbn QgI QR7 QnA Qap Qag Qcc Qak Qj4 QY Q8X Qpv QbQ0 QMi.
Import list.
Import Q8o QgI QgC QzN Qv4 QY2 Q8c QbB0 QbB1 QbB3 Q92 QbBD QxV QvF QoJ QiF Qci Qm8 SiteEm.
Import QR7 Qpv QbPv QbPw QbPx QbPy QbPz QnA QpW Qp7 Qrd QqP Qj8 QmZ QjG QjW QNz QlN Q6g Qd3 Qiz QqU.
Import Qe2 Qrn Qb4 QiT QF9 QaB Qay.
Import Qpy Qje QaC QId QIl QoR QdE QdV QHQ Qwj Qtm QaI Qk3 QDl Qpi QRU QGF Q14 Q2g QVu.
Import Q0c QbS Qh4 QbDl QT8 QC5.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QaF Qjx QaK FrameIterationWork QJ Qac.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX QBF QGX Qnz Qzq Qrg Qw4 Qxb QaG Qd2 Qcc QnZ Qce QBs QbY Qbl Qqn QHE QcW QbZ Qa5 QNk QBe Qrk Qh5 Qqy Qb0 Qt2 Qa8 QbO Qgx Qd5 QJg QLg Qgq QkD Qfa QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qau QHF QOX QuG Q4h QAw Qkf QKF Qba Qct QkF Qw7 QVP Qcw QbV Qeh QAO Q83 QBh Qyu Qjc QTP Qde Qf9 QiD Qch Qc8 QBl QbDc Qjo QpS QFm Qi1 QCU Q3p Qnk QbG QbDd QbDe QbDf QQ5 QbDg QbDj QKv QxD QtV Qj2 Q0t QNC QbK Qrv QaM QbPU QoG Qxu Q2E QVi QGd QrM QvN QbPj Q7n Qey QbQ1 QdF Qai QmL QVv QCq.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QwX Qvp QAF Qrk Qc8 Qh4 Qyu QmZ Qer Q2D QbPZ QbPa Qct QbPb Qv5 QkD QkF QbPY Qia Qjd Qjj QmX Qjv QrW Qet Qb2 Qch QbQ2 Qej QoH Qul.
Import QZs Qe2 QX5 Q0c QXw QcR QdF QG QQ QT QN QJ QZ Qav Qaj QU QY Qaa Qac QdG Qn3 Qga QKd QCM Qvr QtK Quf QYa Q94 QJx QBc QJs Qao QQv Qmy QmL QVi Qw7 QC5 Qai Qdj QbX Qaf QqG QNJ QNZ Qag Qcc QVv QCq.
Import QaF Qah Q8I QoG QiR Qak FrameIterationWork QbZ Qeh QaJ QcW Qj2 Qgq Qb0 QaK Qat QaE Qap Qd5 Qau Qbk.
Import Qn4 QAa Qey.
Import Relations.
Import Qo5 QPT Qbx QAa Qai Qc8 QaM QcM Qrv Qba FrameIterationWork QU QaF QZ Qby QiD Qeh Qa8 Qaa Qab Q2E QY Qa1 Qcg QbG Qn4 QBO Qvz QaK.
Import QvN QFm QAw Qct Qh4 QAF Qzh QuG QbV.
Import panSem.
Import QMZ Qby QuG Qzh QbO Qau Qno Qc7 QdZ Qqn Qap QZ QY Qa8 QaG Qac QJg Qce.
Import lemmas.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY QZ Qiy Qau Qhi Qio QaO QfN.
Import alignment.
Import Qpz Qcc QCO Qjr Qpw QbX Qrx Qcv.
Import QNY QO7 QdZ Qk9 Qfq QaF Qdv.
Import QJE QVH QBF Q9t QUJ QoR Qhr QiD FrameIterationWork QcW.
Import Qv3 QdY QeF QcJ Qe0 Qei Qbn QaC Qbc QnW QDU QQ3 QTn QyS QxF Qrq Q9W Qpj QQo Qbt QmG Q7a Qb9c QQ4 Qb9a QU4 QRG QBr QSN Qb9b QAv Qy7 QqJ Qd3 QWx QoT QUG Qb9h Qhy Q7f.
Import QJv Qpi Qai Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl Qcf QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import QOI QAw QbK Qdb QVi Qbx Qj2 QkF QFm Qh5.
Import finite_map alist.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG QQ QET QN8 QbD Qcv Qpz QcZ Qbt QbX Qrx QDm Qja Qkf QSk Qjr QCO.
Import QdM Qbj Qaa Qba FrameIterationWork QqB.
Import QnJ Qab.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmX QG Qau Q0B QrO Qq4 Qnd Qyr QvD QlY QbW QKE Qzy Q3m QxI QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx Q4X Q5X QP6 QTO Qam QcB Q1F Q67 QUR QtN.
Import Qba FrameIterationWork Qto QwF QY QbM Qa1 QfN.
Import Qyi QiD Qa8 Qfe Qju QBO QP1 QbV QcT Qsz Qxs QoP QD5 QnJ Q5Y Qct Qgq QVv Qox.
Import Qao Qaf Qco Qkp Qsc QaF4 QjO Qdj Qss ProtectedGlobal Qow Qc7 QkV Qx6 QlN Qax.
Import Qbt Qaa QaM QV2 Qi3 Qix Qdu Q8a Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import alist.
Import panProps.
Import Qk8 QoE Qng QfT Qdf QnN QpO Qqg Qj9 QdP Qmb Qji.
Import Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll.
Import QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE.
Import QjU Quc QeY QiY Qzz Qvy.
Import MessageFields Qiy.
Import QNs Qlk QFf.
Import QWv.
Import QIW QJz QOt Qdj QVO QcP Qy2 QaC QaG QaL QpY QDO QDT QxO QeP Qmf QcS Qae3 QZ1 Qvo Qde QbZ Qxp QnJ.
Import Qox Q4N Qje QGF QkF QSD QSg QJ9 QHL Qwk Qm9 QTR QNC QbK QC2 QPT Qe7 QNR QxX Qkx QqJ QI8 QbQ3 QxD QKv QVi QVv.
Import QbQ4 Qpy Qnk Q9J Q9K QMT Q9Y QRU QWe Quh Qb3x Qb3y.
Import Qcr QeN Qvd QbCX QR8 Qes Qgq QfQ QoS QbO QwS Qfa Qb0 Qkk Qnz QI0 QI2 QIA QKT QqK QKl QlM QYr Q0M Q1b Qact QQV QzT Qzq Qtm Qj2 QT8 QCq Qcw QcM Qr9 QbQ5 QtV.
Import BBJump QbQ6 QCx.
Import BBSwap QbQ7.
Import Qsl QbQ8 QAa QiR Qsm QbQ9.
Import Qso BBPc.
Import Qrz QbQA QiC Qqm QbQB QbQC QbQD QVj Qlr QC5 QEN QTy.
Import BBCopy Qoo.
Import Qet Qew QvT.
Import QOP Q74 QdN QpQ QxL QRO QQk QHa QDg QoF QkZ QPY Qb5F Q9M QO9 QgQ QYh Q42 Q9v Qb5G Qb5H QbDB Qci Q6h Q8H Q5L QAf.
Import QIq QdY Qwj QoR Qhr QmY Qa0 QhU QL2 Qpq Qw4 Q73 Qrg Qe8 Qcv QzX Qmu QcN QiL QaR Q9Z Q7w Q0s QcR Q5R Q9e QP2 QoD Qk1 QOw Q90 QbQX Q7S Q7z QAv QdT Q91 Q76 Q86 Qh5 QMF QhC QQ9 Qqy.
Import QbQY QQz Qyx QPa Qxw QAK.
Import QNS QSO QDb QDC Qpz Qjr Qrq QxF QmG QyS QBr QpU Qce Qpj QcX Qd3 Qql QcD QbH QRa Q2W QvL QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QA1 Qj0.
Import Qcd QpB Qsq QES QLr Qbd QGZ QGc QAS Qb5 Qbr QIS Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ QuY QtF QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qar QgH.
Import QNB QJa QNf QHZ Qds QKw QKm QKU QiN QI4 Qxm QEY QaA QbF Qcm Qbs Qbh QaR Qb9 QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QeH Qa7 QBf QMO Qw5 QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH QOY Ql5 Qo0 QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQy QCX QEX QDL QQE Qjq QNH QkZ QxL QRO Q7y QSK QQk Qe0 QOP Qbo Qhy QkM Q5B Qkz QHa.
Import Qlk QcS Q9k Qom QCW Q8b QxO QakY Qmf QaDM.
Import Q6A QTD QbE5 QbQb Qo3.
Import SiteEm Qr0 QsF Qix Qtk PlacedSites Qmo HandlerFam3 Qq3 Qs3 QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb Qbw Qti Qo5 QnY Qsp Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qrt Qio Qe3 QrX Qtd QlP QnV Qor Qkb QtO QsK QfH QeA QoW QtB Qmg QhK Qtr QsN Qtj Qm8 CoreSites3 QaB QqX QsA Ql3 Qy1 Qy9 QcA QoZ Qoj QiF QxP QCQ Qq6 QgC.
Import Qv4 QFq Qun QBB QD2 QE7 LinDom LinRel QEp Qfu QAA QFr.
Import QbQa QBu QPY QbQJ.
Import QbQc QbQd QbQe QbQf QbQM QbQg QbQh QAK QbQi QbQj QGi QbI QbQk QbQm QPR QbQn QbQZ Qcl QaT Qrv QPM QQh QAJ.
Import Qew Qfw QdR.
Import Qsa.
Import Q77 QRo Qbg QOx QHM Q5u Q6B QbM2 QbK8 QbQo QbQq QbQr QbQt Q2W Qu1 QpK Qqa QP1 QaJu.
Import QadL QbJ Qje QcW Qpy Qy7.
Import QN9 QmY QIq QY0 QlJ QqJ QwG Qkx QBK QaMf QbQu QN4 QXc QqD Qci QzE QFz Qxd QtW QaZ QZ5 QaV.
Import Qkp QkV Qmz Qdu Qan QKF QdN QagN Qbn QcR QaqQ Qut Qhr QaqS QadR QadQ QvT QL2 Qa9P QkA.
Import Qx9 QW2 QdH Qgk QV5 QIT QGE QBq QpL QPz QJw Qwx QxA.
Import QNS QvL QRa QQz SiteTracker QDb Qeq QDC Qd0 Qpz Qjr Qv3 Qrq QxF QmG QyS QBr QpU Qei Qpj QcX Qd3.
Import QhF QAv Q9L QDx QSN QLT Qcp Qas Qkt QsL Qwt QIe QbK QNw Qcs Qi3 Qax Qj1 QfR QcU Qbj QkW QSO QWy QbRJ QBx QbRK Qch Qai QAP Qyu Qh4 Qc8 Qaa Qbx Qiq Qns QdY QlL Qwj QoR Qdm Qbz QbE Qmn QaX QaM QDm QaF QET QaKA QjL QDn QX0 QfZ QtU Qiz Qmh Qkr QL5 QjG QnZ QxY QkF QdZ QYC Qk5 QQJ QFf Qgp.
Import Q1I Qno.
Import Q3f Q0L QQp Q2Z QOV Q3I Q2f QbH QYT QYE.
Import QBW QbU QwF Qsk Qx3 QbZ Qbk.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import Qto QcY QCo QCp QFH QGK Qju Qyi QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 QbV QGW QIN QzM QxC QdG Qe5 QaJ Qah Qui QqB QaK Qb4 QdM Qbf Qaf QG Qaj Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM Q0w QNd QhO QbY QbD QbG Q2V Q3o QTt QnO Q36 Qau QZb Q3O QEM QAT Q0k Qby Q4l Q2k QYV QLN QT5 QDA Qzg QLO QaP Qf7 Qs5 Q2l QiJ.
Import QdE QQR QSA QmH QdV Qxb QVr QVA QSJ QVI QSC QAF QBe Qt2 Qi1 Qjo QpS Qd5 QBs Qba QoS Qgq Qqy QzV Qc7 QuG Qzh Q8s QbB Qam Qcv QhU Qwe QlT QjT Qja QcM Qcg Qcx Qrk Qbl Qdb QXM QYX QAw Qh5 Qa8 Qkf QbO Qqn Qce Qb0 QH8 Qrz Qav Qyx QqY QdU Qdr Qaw Qfi QgQ QaO Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import QcZ Q5s Q5Z Qjl Qae QaCn Qad QeP QlC QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY Qa5 QZ Qos QaY QaC QN QT QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import Qb9w Qb9z Q7A Q2j QbAA Qip.
Import QPz QoF Qki.
Import QmH Qae9 QSC QAF QSJ Qkz QBq Qad6 QGE Qgk QkM Qqe QeU QjV.
Import QWw Qd6 QR8.
Import QbCw Qik QbD7 QbCy QEL QbI Qjn QbD6 QbCx QbAN Qhv Qnq QC2 QlJ QEh QVc QbDA Qvd QbDF QbDJ.
Import Qe0 QbDI QqV Q1L.
Import Qyw Qot QhN Qkh Qye QeF QhK Qo3 Qh7 QEr QbDM.
Import QbDN Qjz QbDO.
Import QJb QbHG QbCO QtV Q51.
Import Qad7 QqU QRU QDl QzX QdL QbRL Qfr QbRM Qqm QqY QyR Qfb Qeq QaKv Q2Q Qa7Z.
Import QJw QjU Qio QIT QaL QdE Qacs QnW Qk9 Q0E QGi Qa61 QbY Qi0 QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QNj Qpa QPc QadU QDA QEM QoD.
Import QOq QXM QDm.
Import QNz QmL Qc7 Qmz Qkp QkV QNw Qb4 QbAy QbAx QN8 Qgw.
Import QlO Qo1 QiW Qgp Qkl QpS QaP Qa5 QbD QBs Qka Qcx.
Import Qeg QAn QyC Qdr QkY QaY.
Import QQ1 QwH.
Import Qrl Ql8 Qx5 QET QxW MessageFields.
Import QbDT Qxv QjW Qmv Qs5 Q5J QjA QbDV Qj8 QdG QbBQ QsL QBP Qks Qk5 QaF.
Import QzS QXR QyQ QAT QXf QRY QkJ QbAD QNR QHF Q5S QG1 QdZ QdH QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 Qaqf QHE Qxb Qqn Qt2 Qrk Qby.
Import QOd QV7 Qfa QjN QfQ QwS QiJ Qkk QSf QbO QbDW QbEQ QoB QMi Qj4 Qk1.
Import QR9 Qkx QqJ QwG Qa9a QDf Ql3 QjF QbDL QpP QbDK Qom Qa0 Qqy Qbx QeN QqQ QbEP QXS QbS Qzt.
Import QbET QbES Qil QjI Qbu Qzh Qcg Q3g QcZ QcW QoT Qb5 QIe QVl QkF QYX QJE Qb0 QoS QzT Qh5 QFm Qes Qj2 Qgv QxD QSD QAw QbDP Qgq QbDX QO6 QJ9 Qm9 Qba QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qnu QTR QCq Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker.
Import Qx7.
Import QdY QbZ QN9 Qpy Qje Qhr QaC.
Import QaU Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui Qa2 QQo Q2w QCp Qa60 Q6l QCo QbV QBW.
Import QbER Qqv Q8y QcJ QbG Qbg Q4s Qd3 Qce Qyj Qa56 QNn Qa55 Qa53 Qat QaE QcS QcB QbM Qqd QP6 Qk7 Qbf.
Import QEe QCF QaER.
Import QbNL QjX Qpi QyZ QRl QbEV QUH QJc QbEW Qkd QWN QbEX QYH QbEY QrR QbEZ Qeb QeW QfU Qgj Qg8 Qjf QCg QdO Qgg QaG QqE Qp5 Qdi QfF Qbm Qfs Qv2 Qly QnK Qfp Qb3 QvB Qfn QiH QAe Qdm Qgh Qbc Q0O QLV Qbe QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN QgJ Q8C QA4 QbK QlN QaAC Qgl QTw QgH QcQ QzI.
Import QuY Qcp Q3A Q71 Qr1 QjS Qb9 Qoy QnQ QTb QAu QeQ QgT QNG Qaix Qar QaA Qbh Qcs QdA Qaiw QfX QNq QdC Qgr Qkn Qgc Qgn.
Import QQK Qcy Qj5 Qcz Qdu Qjg Qm2 Qii QW5 QcK Qbs Qgs Qai QfD Qha Qg3.
Import QN QT QJ Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC QaZ QQ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qa9 Qb1 Qc0 Qaq QaI Qfh Ql7 Qbo.
Import Ast HostMemory.
Import Qb21 Qvc Qfc QdC QE0 QbU Qpg QEk QD0 QSl QTw QeQ QbF QbY Qadd Qb9 QVz Qfh Qp2 Qade QjS QHH QAu Qacz QtF Qad0 QuY.
Import Qn5 QnK QfV Qh3 Qcm Qbs Qf6 Qeb Qb1 Qgr QiS QgH Qbq.
Import Qaao Qacw.
Import Qoy QQD Qkn QdA Qcy Qj5 QgN QFI QsV QiQ QZh QAI Qa6 QxH QBY Qb7 Qym QgJ.
Import QTi Q7P Q6x QZC QhF Qb5 Q8k Q8K QwR QZD Q6X Q8l Quw Qaz Q1J QML.
Import QO4 Q9d Q8m Q9i Q9s Q9H QXZ QgB Qaid Qaj7 QCD Ql7 QP2 QoD Qa9 QaA QaW QmI Qas Qa3 QiN Qaif Qaih Qaig Qail Qcp QPA Qaip Q3A Qaj8 Qain Qaim Qm3 Qb9J Qb9K QTb.
Import QcD QaO QaP Qg1 Qfs QdR Qdd Qbf Qc1 Qlj QbN QgO Qai QbE QgM QfZ Qck QlG QmD QmE Qjf Qdy QcQ Qdi QdO QlI Qiw Qjm Qdn Qgj QhS QfU QfF QmC Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ Qd4 QA3 QfS Quo QcK QDH Qip Qbd Qsb QDY QDZ QD8 Qbp Qcf QDy Qe8 QDz Qc9 Qa7 Qdg Qdl QaVg QaYA QqW Qrh QpV Qxj QxM Qjg Qcz QaYB Qii.
Import QQK QNq QajG Qb9L QWq Qxn Q5I QSw Qs4 QPQ Qbh QU2 QXJ.
Import QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QNe QaI QgT QwN Qr1 Qgl QNG QeI Qaiy Qaj1 Qb9M Qb9I Qb9N QnQ QZ9 Qbc QBA Qtq Qfu QxK QAc Qc5 QbJ QaB QHX Q28 Q1U Qfj QvJ QG QacT QaN Qac Qb9P Qb9O QOQ QgG Qqq QOL QbS.
Import Qa2 Qdj QaK Qah Qat QaE QbH QyF QajD Qdk QJe QfX QfR QsC Qbr QbX Qcs Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qae Qv6 QMQ QiU Qfl Qy8 Qrj Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QfE QeB Qge QdS QoM QcG Qdx Qi3 Qgm QR8 QPS Qes Q1L Qvd QeN QoS QEM QaR Qbo Qad QbI Qjn QCF Qeq Qnj QVc Qh7 Qye Qi2 Qaa QlJ.
Import Qag Qaqf QHE Qaqg QGX Qzq QcW QbEY QbEZ Qkd Qyw Qfa QwS Qqv Qg2 QRg Qcn QFy.
Import Qwt QadH Qxk Q7B Qav Qaj QdK QjC QrB QbCQ Qbe QRn Qa0 Ql8 QpY QbCS QbCR QLg QeF Qe0 QbCV Qwk QbCW Quh QCS Qbu QJ9 Q9N.
Import QBq Qgk Qbt ProtectedGlobal.
Import QbCP QVb QjV Qkx.
Import Qak Qgd QaFW Qx3 FrameIterationWork QbZ Qeh Qdr.
Import QQ5 Qaw QEh QQV Qsk QaC Qyk Qa8t QB2 QeU QbCN QadG QNC QbCO QJb QdN QO6 QbCf QbCg QbCe QbCb QbCd QkJ Qgv Qt2 QEL QoF QMT QtV QBF Qnu QC2 QbCp QEN QyR QN QT QU QcL Q69 QZ QY Qap QQ QGz QnY QbK QdZ Qby Qf9 Qau Qce QbD QaY Qa5 Qih QaG QaF Qj2 Qgq Qh5 Qqy Qrk Qb0 Qqn Qd5 Qd3 Qbb Qa8 Qar3 Q35 Q53 Q5A QJ Qaf Qab Qcx QaL Qbl QhO QcY QPT QbCk QbCl Qo3 QQd.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qjd Qjj Qia QqB QXs Q7H Q8v Qna Q2y Q0v QmX Qm6 Q0q QmW Q9I Qjv QrW Qet QbBV.
Import QTY.
Import QbBy QbC0 QbC2 Qh7 QOI QbC1 QbC3 QiC QbC5 QbC6 QbBt QbC7 QlM Qki QiX QkX QhK QbC8 QbC9 QbC4 QyR QDl Qpi QbCA Qmg QhI Qe3 QbCB QbCE Quh QXX QI8 Q35 Q53 QM1 Qe7 Qeq QnC QbCq QbCG QQX Qye QVc QC2 QlJ QbCJ.
Import Qk2 QqS QbBp Qnu Q45 Qi2 QbCr QqK QbCs QbCt QbCu QTy.
Import QzT Qcr.
Import QbA2 QYV Qzg Qf4 QbA5 Q7A QzS QmI QjU QsU QLv QPN Qb9l Qlk QbA6 Q2l.
Import QgU Qi5.
Import QbAC QRV QAT QXR Qpz QEM QDA.
Import Qm3.
Import Qmv QsL QbAF QlO QkT Qvd QbAS QbAR QbAA QPm QeP Ql2 Qg1 QgA Qos Qi6 Qmk QnU QlC.
Import Qnl Qvk Qeo QxB Qph Qy3.
Import QPu QLC QuW.
Import Qx0 QaCj Qef Q6e QRY Q6M Q5Q QaBh QS1 QyQ QSs QRW QSF QSG QyO QLR Qs6 QPK QgZ QSp Qx4 QTa QSH QTI Ql5 QKb QTB QQL QJC QK3 Qk0 QT6 QTQ QTC Qs1 QTp Qy5 QCG QIE QjQ QWT QWU QUi QXl QXx QXu.
Import QX7 QXm QX4 QabV QYN Q3G Qabb Qabf Qabc Qip Qdk QbEY QbEZ QadD QadE QadF QaAB Q51 Qar0 Qt2 Qgq Qrk QbBx QbBd Q7B QrB QaMk.
Import QbDa QbCU Qgv QkJ Q9N QUJ QCS Qwk QbO QHL QuX Qxk QdD QhQ QMT QEL QWe Qei QoF Qb4D Qka Qo3 Qb4E QO6 QPS QoS QOd QG1 Qkk QWw Q2P Qb7b QbEx QP3.
Import Q2q QaZZ Qcw.
Import QLN QT5 QjA QjW QaqU.
Import QbEz QbBQ QfQ Qs5 QbDT QSf QiJ Qj8 QV7 QwS Qes Qb0 Qh4 QkD QFm QXS QeN Qzt Q3e Qgs QfD Qha Qg3.
Import QeK Qem.
Import Qhj QfY Qhl Qg0 Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj Qhp Qgz QbT QhY QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qff QeS Qev Qf0 Qgr QiS QFI QsV QiQ.
Import Q8K QZD Q8l Q1J QXZ QwN QXJ QU2 Q9d Q8m Q9i Q9s Q9H QpL QBX Qmt QiO Qom QqV QeY Qyj Qks Qrl QB6 Qk5 QkU Qth QuB QC3 QDj QCz Qqi QtM QEK QDQ QCL QDI QDE QF3 QBt QGY QHk QmH QHc QBP QHd.
Import QYF Qadt QajN QajS QVu QajW Q8L.
Import Q8w QajJ.
Import QadZ QaMj Qada.
Import QEB Q2z Q5g Qads Q8g Qajc QiA Qajs Qajb.
Import QbF4 QAU.
Import QZ9.
Import Qrg QbF5 QbGl QbES QbGm QbGn QbGq QbGr QbGs QbGj Qpa QbGt QbGx QbH0 Qaja QbGa QbH5 QuJ Qjo QkF QbH6 QbH7 QGF.
Import QbH8 QbH9 Qpy Qcg Qje QbHL.
Import QGf QbEw QbEy.
Import QWv.
Import QNG QgT QbEa QPQ QxJ Qgd QEh.
Import QVH QbEu.
Import QakM QbEv QnW Q1y Qqv Qkd QIl QHQ Qb9e QO7 Qqf Qfq QakV QoR Qwj QoT Qfa Qyh QSw QTw.
Import Qadb QC1 Qadl Qadm Qadc Qadn QO4 QPA QgB QG6 QV6 Qr1 QeI QajY QajZ Qmf QTb QWV QFy Qj2 Qd3 QbK Qh5 Qqy.
Import Qou QCw Qkt QVz QD0 QSl Qacr QaxZ QDL Qt6 QaxY QEX QCX QHZ Qawh QIm Qb0B QaxR Qax5.
Import Q0w QaMT QdT QfZ QrR QbHM QKJ QbNM Qjh Ql9 Qkh Qow Qa9M Qss Qix.
Import Qxe QxU QaCz QaCx QaDH QaDK Qxw QaDJ QaDG QbH Qik Qyv Qqj QkK QvU QlQ Qa3K Qkp.
Import QacN QDU.
Import QacO QE0.
Import ReachReturning QXY.
Import Qrb QVD Qsi QkC Qado Qhy QadY QOP Qe0.
Import QjF QhN QnT QQR QQQ.
Import QVG Qgy Qv3 QwF.
Import ReachKey QHu QK6 QE1 QEk QbU.
Import Qqs Qvr QqO Qvi QeM Qi3 QfR Qya QzH Qpc QBd QaCv QyF QaMn QaMq QGn.
Import QaMr Qgk QxF Qxd QeU QaMU QeD Qf1 QP7 QjI Qk7.
Import Qxa QbM QbRP QRZ QpY QAs.
Import QCD QaAl Qacq QZW QAJ.
Import QbRQ QEs QbRO QbRN Qil QpP Qpg Qbx Qa1 QCT Q9c QeF QkA.
Import QbBX QbBa QbBb QbBZ QdY QlL Qcv.
Import Q3W Qmp QbBl Qwo QayX QCC.
Import Quz QbRV QbRU QtP BBCall QbRS QbRR QbRW QbBc QbBz QbBu QbBs QbBo Q93 QbBr QbBY Qmh.
Import QcC9.
Import Qfk Qdq QdJ Qck Qbi Qf3 QfC QaZ Qfy Qf2 QeG QcU QeB Qd4 Qdn Qc6 Qdl QcE QfB QeL Qft Qf8 QdS Qgb QeC Qhb Qgm Qg6 QgW Qge Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qd9 QhM QbW QfA.
Import Q6r Q59.
Import Qac2.
Import QcS Ql8.
Import Qauy Qav2 Qfc QtD Qr7 Q6H Qaz2 QazI QazJ QazK Qi7 QanC QcF Qci Qgx.
Import Q6L Qwr QQC Qabp QxS QbN Qe6.
Import Qyp QvW.
Import Qahn Qii Qrh QWJ Qac6 QCe Qac1.
Import Qgl Qad3 Q6X.
Import QCP QacA QaiY QaiX QwR QacC QaiZ Qaia Qaib Qaic QacX QacW QacZ Qacb QaiP QE9 Qaap.
Import Qkn QfX Qco Qgc Qgn Qcz Qj5.
Import QfU Qgj Qg8 Qjf QCg QdO Qp5 QfF Qfs Qv2 QvB QAe QLV Q8C.
Import QI7 QQD QacJ.
Import Q7P Q6x QacU.
Import QgH QnK.
Import QOW Qa6 QML QgJ QacB Q5P QacE QacG QZ8 Qmn QVy QgO QjL Qc8 QL5 QgM QdR QV3 Qjw Qjm QWd QiT Qvg QmJ QyE Qfw QXk Qrn QvC.
Import QXd Q5z QnZ FrameIterationWork.
Import Q4Q QSW QPP QTo QTu Q2d Qfv.
Import QaY QgG QPk Qpm QdI Qabx Qih QeW QqE Qly Q68 Qac7 Qac9 Qsk Qx3 QbZ QaJ Qeh Qbk Qat QG3 QiD QcZ Qto Qba QFH QGK Qju Qyi QGD QGh Qf9 Qf5 Qd2 Qi1 QGW QIN QxC Qq5.
Import Qct Qw2 QD5 QnJ QJm QNd.
Import QoM.
Import Quf.
Import QNJ QNZ.
Import QacD.
Import Qdi Qfl QfE Qcn QaS Qb0N Qb0P Q6s QB1 QKN Q9b Quw.
Import QaiG QZh Qac5 QacH QTi Q8k QZC Qajx Qacc Qacd QaiQ QacY QacI QaiT Qb0O Q6c QacV QaiR QaiU Qace Q8M QcCB QcCA.
Import QjG Qch.
Import Q85 Q5C.
Import Qbz.
Import QdQ.
Import Qb2.
Import Qb7.
Import QLW Qof QpV Qp3 QGu Qbm Qvb QxH QgN Qym QK5 QOD QPv QA4 Q70 Q6W.
Import QCB.
Import QaNb Qb0R Qsh QZG.
Import Qc2.
Import QBY QGa.
Import QjR.
Import QIZ Qib QKB QNN.
Import Qa7.
Import Qc9 Qdw Qdp Qex QiH.
Import Qb0Y Qb0X.
Import Qcl QdM QcP QgP QaT Qc5 QcH QcV QlW QbL Qld Qll Qcs Qb0b Qb0c QcC7.
Import QbRX Qi8 QbPm QiZ Qfe Qb0W Qo9 QJ6 QvS QHr Qc0 QP9 Qb33 QYi.
Import QbPn.
Import QbPq QbPs Qej QcCE QbIA QbLX Q6f Quk QbPr QbPp Qac3 Q52 QiI QgQ.
Import Qul Qk3 Qwm.
Import QcCG QcCF Q9h Qd5 QaqV Qacn QdH Q0c QbAM QX5 Qak7 QdF QZp QKd QaEr Qacm QWG QaA5 Q89 QaA3 QaG QhO QjO Qmy QaA9 Q1p.
Import QQv Qbv QwY Qzv QbG QjC QaEu Qjx QaMv Qabw QUh QXw QaEw QaEx QaEy QaEv QaF3 Qno QaF6 QaAa Qa5t QdA QacK QNF QSV QAl QPW QaYU QacL Qcf QAI Qw3 QVF QCb QgE Qo1 Qcx QiW Qkl Qqn Qk1 QaiS QVN QV2 Qc7 Qsc QkV QmL QNz Qn4 QoH QMs QOq QaE.
Import QhF Qb60 Qb9f Qad5 QFY Qce QFu QdZ Qb0Q Qayq QdE Qgp QnO Qgw QV1 QdG Qde Qui QbV QaAG QW1 QUR Qe5 QaAH Qacj QaRL Qaci Qj4 Qack QadX QkI QzM QcC8 Qxy QdV Qh8 Qbt QA0.
Import Qb3C Qwu Qn3 QyM QqG QQB Qcc QbX QJh QPb QtA QbY Qbl Qav QoD QBZ QcN QiL QIG QbJl Qic QgF Qe2 QdL Qky Qbo QXv QD9 Qg2 Qabv Qeg Qb4 Qdj QaK Qe9 Qaj Qai Qcb Qb3H QbJt QEF QbJs QbJv Qb3R QdX QgK Qcy QDD Qaz QTE QbJw QacF QQN QHU Qi0 QrE QBc QJs QJx QbJx QYQ QbKD QbI0 QbK4 QbK6 QbK2 QacP QQ7 QLF QbJz QbJy QbK1 QLi Qt4 Qb3I.
Import QYO Qbu QdN QOv QgI QcD QcR.
Import QA7 Qcm Qbs QaW QcK QaQ Qbd QwT Qb1 QoX Qig Qfd Qk4.
Import QawD QawF Qaw9 QWo QU3 QfJ QaEo Qaw8 QfS QbHh QawI QbHj QwG Qkx Qjz QtK QVw QbHi QqJ QbI4 Qbf Qbe QbI7 QbI8 QaV QO0 QbNw QbS QazO.
Import Qdm QaX Qa8 Qa5 Qfn Qau Qhi Qnh QoL QoV QmT Qdg Qhm Qe8 QrL Qdu QFn QFU QqR QbD Qao Qak Qfb Qbn Qda.
Import Qgg Qyd Q0O QMS Qeb QbC QbE QaNd Q5O ProtectedGlobal Qa2.
Import Qbj QbB Qbr QcY QzP Qga QMr Qaad QAH Qxj QaA8 QVq QaO Qbw QaL QjM QFj QaF QA9 QbPt QcCC QFL QuT QC0 Qkr QiV Qmi QOe QCM QbKp QbIe QbIf Q18 QbKE QHb Q9n QbIZ Qbg.
Import QpQ SiteTracker.
Import QbKG QcCH QbIY Qbb Q6O Q7g Qar QcCI QcCK QbKF QM3 QCc Qdc QGM QaU Qnm Q0h Qah QQW Qnq QaB Qhv Qlx QjS QbJ5 QOR QBg QxL QazQ QO9 Qxm QzO Qsq QkZ QaD Qbq QiN Qb5 Qby Qap QbA QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QZ QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qa9 Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI QbP QawE Qw5 QaR QaA QC7 Q21 QbF QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas QaI Ql7 Qa3 Qatq Qh3 Qcj Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca Qcq QeR Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qjs QaD QgU Qm0 Qj7 QC7 QQr Ql7.
Import Qn0 Qb7C Qb7B Qay9 QBG Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd4.
Import QbIf QbId QbKF Q7g QbIe QbIc QO0 QvB QqE Qly Qh0 Qb8P Qiw Q3G QWM Qb9 QR6.
Import Qfh Qc0 QbKH QjH.
Import Q63 QbKf QbMD Qky QhF QbKa QbMI QbMJ QbMH QbNw QazO QcCJ QcCM QbMO QHG Q1u QcCK.
Import QcCO Q0u QcCN.
Import Qb5 Qby Qb3C QOv Qn1 QeJ Qic QfJ Qga QBc QVq Qb3E QcR QdT Qb0I QbP Qg2 QJs QJx Qt4 Qb3F Qb3G Qb3H Qb3J QiI QbF Qhm QaN QbEL.
Import Qmw ProtectedGlobal Qbr Qbp Qyk QjF.
Import Qa2 QaeX QHU QsU QMh Qbb Qpm QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak Qwa Qbm QgM QgA QVa Qdq QUA QWf.
Import QarN QuP QYs QzZ QSu QSe QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj QbME QbKb Qd8 QaA Qbd QcK Qa9 QaI Qbq QaW Qd6 Qbh QaR QYR QRu QqS QiK QRh Qem QnK Qgh Qme QcE Q79 Q8U QHX Qb3 QfV Q8t Q4Z Q8V QaNl Qlh QdO QcQ Qfp Qdi QaH.
Import Qh3 Qk2 QaQ QcC.
Import QbMG QbMF QM3 QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe QmI Q2B Qav QbI6 QbI9 QCc QbI8 QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3 QbIW QbIX QbIY Q9n QbIZ QcD QgI Qac Qbg QbIa QqG QrE QCM Qag Qcc Qdy QbU Q1p QbIb QIw Qcp QQW Qdc Q9E QbIz QbJ0 QbJ1 QbJ7 QbJc QbJV QbJW QbJY Qfl QbJa Qay QdA Qfu QbI QaZ Qbw Qb14 QahH QaX QayM Qb1A QSY QFk QbC Qcl QaT QAA QcV QFD QaKi QayJ Qb1D QFG Qb1F Qb1G Qmg Qb1H Qb1I Qb1B Qb1C QbJd QbJe Qb1J QGb QFK Qb1E QdK QjC QdR QayI QCl QyG Qnq Qo3 Qkx QwG.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qci QU QY.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18 Qj1 Qqs QG QcU Qan Qaj Qkc Qcd Qmd QfE QdN QhC QpQ Qah QaU Qbn QbJR QbJS QbJ8 QbJ9 QAL Qbt QbJg QbJf QbJT QbJU.
Import QbJJ QyG QbJN QbJQ QbJM QPU QbJF QbJH QbEI QbDx QbDw QbEF QQW Qhv Qcp Q0h Qoy Qip Qlx Ql7 Qfh Qb73 Qbq QaH Qax9 Qnm Qbj QhC.
Import QbT Qa7 Qbv Qc1 QbJa QbI3 QVw QM3 QbKf QbKe QCc QbJ0 QtK QEy QgJ QaD QeH Qav Qaz Qb7 QcG Qa6 Qar QbKk Qyl QjC Qdl QeL QbC QaJ.
Import Qor Qalg QcA Qeq SiteTracker Qd0.
Import QO0 QtI QbIx QpQ QbIy QaC QUS Qqo QtW QbE QbI8 QbJ3 Qcl QaT QHG QbJ2 Qnq QbMI QbJ4 QIw QWM QR6 QaI QaA QaW QaQ Qcm Qbs QbF QbML QcO QcE Qc9 QdK Qbi Qts QbMN QbMK QbJR Q9E QRP Qci QRh Qb5 Qby QjH QGM QbQ Qas Qdc Qa3 Qdy Qf6 QbMG Qbh Qt4 Qjn QbP Q2B QdI QaN Qyk Qds Qir QfN Qhm QaO QayL QjF QaB QbI QiY Qb3 QbiS QbEL Q18 QbKa QbKP QbMJ QcCP QcCQ QbIc QRu QaEv Qc6 QvB QaMq Qa4 Qbf QaMn Qvu QaMu Qi0 QaMo QaYR QacR QacQ QacP QacS QeD Qqq Qbm QgG QHU Qau Qa5t QaAa QaEx Qkx QwG QqJ Qaw QQ QdN QaR Qic QfJ Qaq Qn1 QeJ QfG QbA Qa9 QZ QbX Qab Qaj QQ7 QrE Q9l Qbe Qac QOv Qbg Qb3h QxK Qb0I Qam Qcy Qbn Qgg Qyd Qb3i QjM Qq5 Qct Qw2 Qbu QaU QJ Qaf Qao Qag Qcc QaP QdG Qfb QN QU Qiy Qah QcD QT.
Import ProtectedGlobal.
Import Qa0 QcZ Qap QaY QaL QY QcCR QTE QbMM QdT Qa2 Qco QpD QbL Qmd QfE Qfl Qc4 QaS Qdx QaM QG Qvi Qi3 QfR QdA Qcs Qax QcR QaV Qaa Qad Qae QbMO Q1u.
Import HostMemory.
Import QbCL QbCK QbCI Qba Qcg Qrv Qot Qfb QqX QbCM Qbn QdZ QRK Qtl QIY Qa0 QaO QaG Qgy QfN QaC QbJ QaY Qdr QcJ QaB Qa8e QFV Qir Qsw Qa8f Qpm QoM QcX QQJ Qa5n Qa5m Qa2 Qy2 Qak QaL.
Import Qa8g QsK QCl QFM Qua QPU Qhi QdI.
Import QbCN QRn Qfu QdA QbI QlM Qsr QGj Qeq QbCH.
Import Qhv.
Import QbH QnL Qgk Qei Qd3 QVc QJb QyR Qnj Qj2 Qb0 Qh7 QbK Qye QeF Qi2 QEh QC2 QlJ Qgl Qaid Qr1 Qa9a QuX.
Import Qb3K QiG QbKQ QbMH QL8.
Import QWY QbJq Qic QfJ QfG QcCT QcCS QbJr Qoy QbKf Qn0 QSn Qk4 QjH QR6 QCc QM3 Qjn QaR QKb Qfh Qs1 QaZu QaZg QIE QaI Qo0 Qcp QCD Ql7 QXt QaJq Qabi QCw Qkt Qbh QcCU QeQ Qb5 Qby QiK Q2P QiI Qap.
Import QFl QsG QsO Qdh Qez Qfd Qog QbA Qa9 Qbq QcK Qbs QaQ Qcm Qdc Qas Qaq Qaz Qar Qb1 QaH Qac Qjs QdW QauC Qhz QbP Qig Qtx QPO QgF QmQ Qa3 QHm Qau5 Qob Qvj QavE Q0O QLV Qvb QFo QnK Qb3 Q2O QTe Qb2L QcQ Qb2V Qb2U Qb2T Qf6 QnQ Qcj Qd4 QaW Qiv QXB QXj Qme QKc Q3y.
Import Qlh QeW QcC.
Import QoX Qbm QbKb QRh Qd8 QNT Qb9 QbMF QbME QbMN QbMG QbHM Q3A Qaie Qk2 QYR QcCV QbHO Q71 QgJ QcCW QcCX Qeb QXZ QdK Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc Qb3h QxK Qo3 QyG Qco QbKd Qsa Qbb.
Import QDJ QPw QAm ProtectedGlobal Qe6.
Import QbJb QbJa Qnm Q0h Qay Qfw.
Import QbJ9 QbJg QbI4 QVw Q18 SiteTracker QtK QbI8.
Import QvC QEo Qcd QgO QDr QagU Qkj Qkc QdJ QmO QJy QED QagV QahF.
Import QbMM QHU QxM Qxj Qp3 QqW Qrh Qfy Qm2 Qjg Qj5 QbMO QQK QbMP Qvi QwQ Qqs Q4g Qzk QeA QfH QaZ QqJ QwG.
Import Qi0 QiV QaYU Qga QZ Qzv Qb4 QrE QaEx Qkx.
Import QbC QaT Qcl Qbr QsC Qaw QU Qbi QbN QbHk Qagg QDw QDq QbG Qew Q3z QvE Qa4 QaeL QyF QEf Qcf.
Import QbJh Qkp QV2 Qc7 Qss Qdj Qi3 Qix QkV QVN Qno QaF3 Qe2 QbI0 QTE QbI1 QzG QC9 QyE Qc4 Qdx.
Import Qc1 Qeu Qcw QgI QcD Qbe QbX QdN Qbu Qah Qbt QjO QjC QaCw Qsc Qbd QgP QbB QaEp QaEt QBc QY QcG Qbv QaK QaYR QUh QeL Qa7 Qii Quf QQv QwY Qdm QeK QAe QlU QOh Qb8 QcF Qne Qcn QaM QaS QfB QT Qbj Qab Qan QdD QaWw QCP QaEu QbE QfY QaN QaYV Qax Qb3P Qya Qcy Qag QaMn Qvr Qav Qaj QaP QQ QQ7 Qcz Qai Qaqa Qaf QfZ Qao QJ Qaa QN Qae QaU QG Qam Qgc QaYX Qaqb Qad Qgn QbJi QZ9 QaMo QaMu Qvu Qau QbJj.
Import Qap QcCY Qvu QbJk QbMQ Q1W QWY Qb3m QSn QdB QaA QbF Qar QvC Qa9 QaQ Qbd QaW QZ Qaq QaH Qb3I Qyd Qiw Qcl QwY Qde QdG Q4h QiO.
Import QcCW Qb3n Qc6 Qgg.
Import Qb3R Qcy QdN Qbu Qbe QcD Qac Qbn QaU QgI QQ QG Qaf Qab Qbo Qae QcN QaR QbP QU QN QT Qaw QTE Qb3h QxK QHU QdT Qa2 ProtectedGlobal QwG QcR.
Import QcCa QcCZ QcCb Q9l QOv QbKl Q8a Qad QA2 Qak Qbj Qpb QaY Qv9 Qax QBd QAL QJ Qaa Qao Qdu Qag QY QaO Qbt Qam QbI QbX QcCc QcCd Q1u QCF Qhv Qah QaC Qa0 Qqo Qjn QaV Qnq.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QcCe QcCh QwG QbMH QbHs QcCc Qam Qnq.
Import Qc6 Qgg Qp5 QfU Qdy QfF Qly Qdi QqE QYM QBM Qax Q0h QjO Qde Qah QbX QaU QcCi QcCW QnQ QvB QiK QcCU QtK QQd Qo3 Qaby.
Import SiteTracker.
Import Qn1 QeJ QfG QcCK QbMG QRu Q9n Q1u QcCJ QbIy QbC QcCj QbIZ QbIY QOv QaV.
Import QbiS QN4 QBK Qjr QRo Qbg Qbf.
Import QbU QQo Qbt ProtectedGlobal Qa2 Qak.
Import QOx Qbm QhF QZD Qpm Qbb QDx QaH QaL QaZ QfH QeA Q4g Qcd Qzk QsK QaP Qb07 Qas Qa3 Qbh Qcp QeQ Qby Qql QbP QbiT Q6C Qjn QG QT QN QJ Qaf Qaa QQ Qap QkA QbLD QHM QcA QbJ Qay Qyk Qew Q7R Q5u Q6B QbLF Qbo Qac QY Qpj QU Qab Qad Qae QZ QbLE.
Import Parameters.
Import QgN QAI QcCk QbLG QfZ QcCb QcCa QiG Qb2y QcN Qb30 QDp QTJ QZX Qb3p QWY QiL Qb3q QFQ QFt Qtn QdB QZi Qew QCI QWn Qbo QbKz Qb4J QaxY Qb8S QcCS QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz Q1i Qab Qd6 Qn0 QfG QRu Qb37 Qb36 Ql7 Qb3L QbJp QSn Qoy QcCU QcCl QbJq QnQ QcCW QcCV QaZX QcCm QcCi QQ QaH QcQ QYq Qaf QfI QT QN QGA Qbc QU QY QJ QG Qaa QxG Qds Qbu Qac QaO Qay QaZY Qbm QcJ QKN QaN QaX Qsb QaD QZ QaL QlJ QA1 QtH QaC Qfc QgA Qpm Qaah Qae Qi6 QdI Qaae.
Import QgU Qaai QbB Qaaj Qda Qdz QiI Qb8R QeQ Qcp QI9 Qi5 QbKy QZJ QKZ.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt.
Import Qb3n QdN QgI QcCZ Q9l QOv QaV.
Import list rich_list.
Import QxP QiF QbB QBd QwQ QqK QcCa QcCb QcCZ QcCd.
Import Qnq QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbEC QbKs QbKv QjO Q0h QbLH QHM Q6C Qao Q1p QtK Q9h Quf Qo2 QbE0 QGj Qax Qan QG Qbj Qkc Qcd Qav Qgu Qqs Qj1 Qix Qcw Qai Qau QbE QcG QfR QbLI QbEB Q19 QaB QT QU QZ QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qam Qay QbX Qad QN Qait Qa2 QbI QaO QcCp Qbo QbKw QcCo.
Import QcCq QcCr QcCn Q9n QcCj Qd0 QcCJ QbIy Qci QcCs QcCt QcCf QcCg QcCh.
Import FunctionalExtensionality PropExtensionality.
Import QcCf.
Import QbPl QbPk QaEz Qdj Q85 Qb0R Qic QbG Qfe Qw3 Q2q QvS Qai Qau QjL QAl QdL Qe9 QV1 QiW QbD QcH QCb QaK QbB QlW QdG Qap Qgp QEH QxR QlU QdD QbPr Qe2 Qj5 QaY9 Qdw Qb2 Qgz Qex Qdp QaNl Qsh QaZH Qd7 Qon QaZK Qak Qbb QXq QXr Q20 Qfu QF1 Qaw QnO Qc5 QbJ QMh QaO0 QaO3 QaC Qa0 QaZ9 QaS4 QaB Qru Q4Z QNh QaZA QaZD QaYc QaYf QaNT QaYP QaYG Qab QaZG Qdm Qcy QHX Q1U QLV QeK QaYC QiH QiT QaYF Qk2 Qcq Qf0 Q3e Qbs Qcm QaA QcCu QM3.
Import QbKj Qts Qb7 QeL Qc9 Qao Qc4 Qdx QbBm QbBn Qav Qaj Qbd Qaz QbT QT Qag QaT Qa7 QaD Qbi QQ Qaf QJ QfC QaS QbE QaZI QbC Qaa QN QG QAR Qbv Qc1 Qda Qam Qay Qad QbKl Qdz QcN QbLH QbKv QbF QZi QjH QL8 QiG Qb8R QdB QaI QaP QEy QgK QeH QbMO.
Import Qul QcCF.
Import QcCI QTe QWn QcQ Qb1 QaW QaQ Qd4 Qbq QaH Qas QbA Qbo Qae QZ QcK QY QU Qac QcCN QA9 QiZ QcCC QcCO Q0u QcCv Qtn.
Import QcCz QcE1 QcD8 Q2a QcCy QcE2 QcE3 QZK.
Open Scope N_scope.
 
Theorem Yhp9 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yhli(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(AtP:reached QG.entry_call start preparation p)by exact(Yn _ _ _ _ _ _ Rp(Yec4 p)).
pose proof(path_mapped _ _ _ _ M AtP)as Mp.
pose proof(Yn _ _ _ _ _ _ AtP V)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men At)as Ms1.
assert(Fn:FLOOKUP Yh(strlit "set_delegation")=Some([],(Yct,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as Shape;subst body.
assert(Rcall:reached YaY en Yct(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
set(call:=set_locals ls(dec_clock s1))in*.
assert(Same:Yy call=Yy p)by exact(eq_trans(Yg1T en call(proj1 Men)Rcall)E).
pose proof(path_mapped _ _ _ _ Men Rcall)as Mc.
assert(DomC:memaddrs call=memaddrs p)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be call=be p)by(rewrite(YGy _ _ _ _(Yn _ _ _ _ _ _ Ren Rcall)),(YGy _ _ _ _ AtP);reflexivity).
destruct Sc as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&Ix&B88&Pk&Cover&Opk&BsA&ArrF&Jp&StP&RdP&JbP).
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
pose proof(Yyd p call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst Same)(f_equal snd Same)DomC BeC Own(conj S Ix))as ScanC.
assert(ActC:FLOOKUP(globals call)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd Same:globals call=globals p);exact Act).
assert(Rd:eval call Y6X=Some(ValWord msg)).
{ apply(YeI call child 112 msg ActC(Ycg call child 112 Mc Fr ltac:(lia)eq_refl)).
unfold Yj;rewrite(f_equal fst Same:memory call=memory p);exact K. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tps.
assert(RecC:YrP call msg bs).
{ destruct(Recip bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns S)as(ptr&L&Hh&A&B).
exists ptr;unfold Yj in*;rewrite(f_equal fst Same:memory call=memory p);auto. }
assert(Kind:exists raised ret,r=Ydy raised ret).
{ destruct r as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yaf]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yfl6 call t1 raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns
Mc ScanC Own Rd RecC Run)as(written&second&stop2&head&last&te&ben&auths&count&r2&CutBody).
pose proof CutBody as(H&Base&Order&St&New&Sg&Fg&Site&Ev&Good&Clock&End&_&_&_&_&Wh&Sh&_).
assert(Pcall:Yup call bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child).
{ apply(Yfqn s1 call _ _ _ _ _ _ _ _ _ _ _ _ _ Fr eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)P1). }
pose proof St as(hh&aa&Hh&Alh&Limh&_).
pose proof(Yhiw call head bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child written hh Pcall Fg H Hh Alh Limh Fr)as Phead.
assert(T1:clock s<=clock t1)by exact(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ V Rcall)Prep Run).
assert(Rhead:reached QG.entry_call start Ygk head)by exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Ren Rcall)Site).
destruct(Yfqa call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written stop2 owns
Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(Yfqf written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head stop2 Base(Y9n head written second stop2 Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
set(watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w).
assert(Outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yz<=w2n a).
{ pose proof(proj1 Pcall)as(hpR&_&_&_&HR&_&_&_&_&_&MsgR&TopR&_).
assert(Ew:hpR=written)by(pose proof H as Hc;unfold Yo in HR,Hc;rewrite HR in Hc;injection Hc as ->;reflexivity);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n Yz<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite Yq by(pose proof(w2n_lt written);lia);lia. }
destruct(YfwU input ctxt s0 k call D(Yn _ _ _ _ _ _ Ren Rcall))as(st&bsF&wsF&Vst&FromSt&Room&Sp&Keys).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(Yki bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(BsW:w2n bs<=w2n written).
{ pose proof(proj1(proj1 ScanC))as(hw&_&_&_&Hw&_&_&W1&W2&W3&W4&W5&_).
pose proof(YlQ _ hw written Hw H)as Ew;subst hw;lia. }
assert(Jcall:FLOOKUP(globals call)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd Same:globals call=globals p);exact Jp).
assert(Scall:storage_before call tx fence).
{ apply(YDo p call tx fence StP DomC);[rewrite(f_equal snd Same:globals call=globals p);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Same))]. }
pose proof JbP as LogArr.
pose proof(proj1(proj1 ScanC))as(hc9&os9&fs9&wr9&Hc9&Alc9&Limc9&BsTx9&TxF9&FM9&MF9&FH9&Gbs9&Gts9&_&_&_&_&_&Bounds9).
destruct(YCy input ctxt s0 k st Yct call bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0&KL9&LT9&Jst9).
assert(KeepJ:forall key p0 u0,Y5t key ->reached Yeo st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(Yal _ _ All _ _ _ _(YP _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK&CapacityK).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH9:w2n bs<=w2n Yz)by lia.
pose proof(YlR bs BsH9)as KLo.
destruct(YAU start st M(Yae _ _ _ D)Vst)as(buf09&actual9&stop09& (Gj9&_&Cap9&_) &_).
assert(JNames:forall hs,lreach Ygk head YiA hs ->forall p0 u,reached YiA hs p0 u ->Ybt u log).
{ intros hs LexH p0 u R0.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ FromSt Site)(Yac _ _ _ _ LexH))R0)as Full.
unfold Ybt;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);repeat split;auto. }
pose proof(YlQ _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(OwnKb:owns(YE bs)64).
{ apply Cover;unfold YS,Yah,Ydo,Ybq,journal_output_regions,YKw,Ycvq;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log YJ).
{ apply Cover;unfold YS,Yah,Ydo,Ybq,journal_output_regions,YKw,Ycvq;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_&_&KW).
destruct(Bounds9 _ _ OwnLog)as(_&_&JWl).
assert(KHi:w2n(YE bs)+64<=w2n tx)by lia.
assert(KeyArr:w2n(YE bs)+64<=w2n arr+128)by lia.
assert(JLo:w2n bs+80<=w2n log)by lia.
pose proof LT9 as JHi;pose proof LogArr as JArr.
assert(Lay:opened_child_layout p child).
{ destruct(Yg5Q start p(proj1 M)AtP)as(o0&ls0&rt0&child0&t0&m0&Ro&Enter0&Run0&Ep&_).
pose proof(evaluate_clock _ _ _ _ Prep)as Cp;change(clock s<=clock p)in Cp.
rewrite Ep in Cp;change(clock s<=clock t0)in Cp.
destruct(Y1R input ctxt s0 k o0 ls0 rt0 t0 child0 lower D U P Ro Enter0 Run0 ltac:(lia))as(_&Lay0).
pose proof Lay0 as(_&Ev0&_).
pose proof Act as Act0;unfold YF in Act0;rewrite Ep in Act0;change(FLOOKUP(globals t0)(strlit "ev")=Some(ValWord child))in Act0.
rewrite Ev0 in Act0;injection Act0 as E0;subst child0;rewrite Ep;exact Lay0. }
destruct(Ycx2 input ctxt s0 k st D Vst)as(bs0&nib&Gb&Gn&RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bsF).
{ pose proof(proj1(Keys Yeo st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0. }
subst bs0.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached Yeo st p0 u ->FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(BsH:w2n bsF<=w2n Yz).
{ pose proof(proj1(Keys _ _(Yn _ _ _ _ _ _ FromSt Site)))as Kh.
pose proof(proj1(proj1 Sg))as(hq&os0&fs0&ws0&Hq&Alq&Limq&BsTx&TxF&FM&MF&FH&Gbs&_).
rewrite Gbs in Kh;injection Kh as Eb;rewrite<-Eb;lia. }
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
set(J:=fun u:state 64 HostMemory.HostMemory=>(Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA u msg) /\
Yip u written second/\forall a,watch a ->memory u a=memory head a) /\
Yup u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\YcV u tx).
assert(SameJ:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:Y7 x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Yhk8 _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre ltac:(lia)Eq Dm Bm(conj Jx Rx))). }
assert(ActAll:forall q u,reached Ygk head q u ->YF u child).
{ intros q u Rq;pose proof(proj2(Yal _ _(proj1 active_writer_table)_ call _ _(proj1 Mc)delegation_keeps_active(Yn _ _ _ _ _ _ Site Rq)))as G0.
unfold YF;rewrite G0;exact ActC. }
assert(Shead:storage_before head tx fence).
{ apply(YDo call head tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1(proj1 Sg))as(hH&_&_&_&_&_&_&_&_&_&_&_&_&GtsH&_);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rcall2:YcV call tx)by exact(Yhla p call tx RdP(f_equal fst Same)(f_equal snd Same)DomC BeC).
assert(Rhead2:YcV head tx).
{ pose proof Fg as(_&DomH&BeH& (hp0&top0&Hp0&Ht0&Le0) &KeepH).
pose proof(YlQ _ hp0 written Hp0 H)as E0;subst hp0.
apply(YFm call head tx written top0 Rcall2 H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jhead:J head).
{ exact(conj(conj InitialLayout(conj Sg(conj(Y9n head written second stop2 Base Order St New)(fun _ _=>eq_refl))))(conj Phead(conj Shead Rhead2))). }
pose proof St as(hh0&aa0&Hh0&Alh0&Limh0&_).
assert(SubA:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
{ intros b len[A|(-> & ->)];[exact(Cover b len A)|exact Opk]. }
assert(Jlast:J last).
{ refine(YhjV head last r2 J(lower+1)Mh Ev Good ltac:(lia)SameJ _ Jhead).
intros s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2.
exact(YhlZ input ctxt s0 k head en p call child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib log hh0(lower+1)D Rhead Vst(Yn _ _ _ _ _ _ FromSt Site)Ren E Lay(Yn _ _ _ _ _ _ Rcall Site)(proj1 Mc)Site U P Room RoomN Sp BsH(fun p0 u0 R0=>conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0)))ActAll SubA Fr BsO TxO Own Pre BsA ArrF BsW ltac:(lia)OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames Wh Sh ltac:(intros Ews;rewrite Ews in Order;lia)ltac:(lia)Hh0 ltac:(lia)Outside
s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2). }
destruct Jlast as(_&Plast&_).
exact(Yfqn last t1 _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal(@globals _ _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)
(fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)End))Plast).
Qed.
End QcG3.
Module QcG4.
Import Qtn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QP9 QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QcEQ QcER QcES Qw1 QHT QBT QBL Qff Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QRc QcET Qb2u QPO QFE QHr QeE QaD QcEU QoY QcEV QcEW Qmi QcEY QM4 QaR QFl QFo QsG QsO Qd8 Qdh Qfd Qog Qgn Qgc Qcz Qan QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz QZ QaH Qcy QaP.
Import QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qc2 Qam QaV QbJ QaB QnD QcEQ QHT.
Import Qb2R QcEg QcEh Qb2T QcEr Qb2W QcED QcEa QcEZ QRk Q3C QtD QgN Qb1 Qar Qez Qan Qae Qdq QG QJ Qa4 Qbr QeD Qaa Qau QaM Qai QbP QU QN QT QQ Qaj Qaf Qab QeE QP9 QFg Qjn Qb2u Qad Qtn QgF Qc0 QaA Qmi QY QM4 QHr QFE QcEs QcEt QcEu QcEv QiK QiB Qca Qcq.
Import words.
Import asm.
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QoO QWI QaV QWS Qa1 QaM Qag QJP QVE QaX QbC Qmw Qbp QaT QLG Qb1L Q8h Qcf QeD Qao QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml QaY Qau QkR QPL QwB QaX Qbw QoO QWI QVE QGR Qaa Qa1 QbC QaV Qac QaM QMX Qw1 QiB QTk QcEw QcEx Q6u Qb2f QbXD QcEK QcEy QcED QcFS QcE4 QaT Qax Qkh Qbi QcFU QcFV QcFA QcFf QcFh QcFe QcFg QcFX QbXB QoI QoZ Qjn Qaw4 QgF QYj QPO QRc Qcj Q5D QcFP QcFO Qlo QP8 Q8J QTe Qgo Qag QeH Qa7 QjR QcF8.
Import QcFQ Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR QcEa QcEZ.
Import Qb2u QcFW QpE QcFB QcFN QPI QJP Qmw QbW QbX6 QcFT QIL QcFk QcFm QcFl QXD Qcb Qb38 QcFn QHr QcFt QcFv QcEV QoY QSM QRx QcEW QcG0 QcFj QSS QcFi QcG1 QcG2.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let inv:=YkJ bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Y8r start first bs pl rows n bo arr ->YnC start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga first bo arr pl rows n bs ws init) ->
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Yga first bo arr pl rows n bs ws u ->Yga first bo arr pl rows n bs ws v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter/\iteration_descriptor_ceiling iter) ->
(forall pre mid e a mv,reached QG.entry_call start Yai pre ->inv pre ->evaluate(Qc2.fresh_tx_call,pre)=(None,mid) ->caller_path YeE Yeb e(Ydg false)mid ->lower<=clock e ->caller_path Ylp YjI a Yeb e ->caller_path Ylp YjI a(Ydg false)mid ->lower<=clock a ->Yo a mv ->w2n mv<=w2n Yz ->warming_anchor_inputs a/\YTC e) ->forall sc,reached QG.entry_call start YcP sc ->lower<=clock sc ->YNj start sc bo arr pl rows n bs ws bo/\
(forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n arr+128) /\
(forall msg,Ya sc(strlit "m")msg ->YbW sc msg 152/\YbW sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(Yhp4 input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QcG4.
Module Qur.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qlg Qany Qb1N QBL QaM QZ QwI QdX.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import Qb1M Qb1f QF5 QJy QmO Qd7 QfA Qff Qb1h Qb1m Qb1l Qf7 Qfx Qca QXD.
Definition YhpA {F}(first:state 64 F)bs pl rows n bo arr ws:=exists rcs count logs logdata stable data,Yof first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\
YTN first(w2n data+128) /\w2n bo+88<=w2n rcs/\
w2n rcs+w2n count*16+16<=w2n logs/\w2n logs+24<=w2n logdata/\w2n logdata+128<=w2n arr/\
w2n arr+128<=w2n stable/\w2n stable+24<=w2n data/\
Yfg first logs logdata 0 16/\Yfg first stable data 0 16/\
YekL first logs bs pl rows n bo arr(fun c=>c=ws).
Theorem YhpB input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->Yl first=Yl b ->YbR first bo arr pl rows n bs ws ->YhpA first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YekB input ctxt s0 k sys lower D Sys Cut U P)as(b' &out&rcs&req&count&logs&logdata&stable&data&At' &_&Space&Size&Head&End&Stable&Data&Fields&Installed&Lw&Sw).
assert(b'=b)by(exact(YfH start b' b(proj1 M)At' At));subst b'.
assert(F:Yof first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(Yof(Yl first)out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:YTN first(w2n data+128)).
{ change(YTN(Yl first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:Yfg first logs logdata 0 16).
{ change(Yfg(Yl first)logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:Yfg first stable data 0 16).
{ change(Yfg(Yl first)stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_&_&F0) &_) &_).
rewrite(proj1 F)in Bo;injection Bo as<-.
destruct(F0 56 arr(or_introl eq_refl))as(_&_&Arr).
destruct(proj2(proj2(proj2 F))56 req ltac:(cbn;tauto))as(_&_&Req).
rewrite Req in Arr;injection Arr as<-.
destruct(YekO input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)as(pub&rr&cnt&_&_&_&Bs&_&_&Miss).
destruct(proj1(proj2(proj2 F)))as(hp&H&Fit&Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(YekN first hp bs pl rows n out req(fun c=>c=ws)logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity)ltac:(lia)L);try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End Qur.
Module QUu.
Import Base.
Import panSem.
Import QY QM4 Qac QK9.
Lemma YhpC {F}(s t:state 64 F)bs tx msg fence first:Yl t=Yl s ->YL0 s bs tx msg fence first ->YL0 t bs tx msg fence first.
Proof.
intros Frame(sender&regions&Cell&Query&Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>Yj z msg 16)Frame)Cell).
- exact(conj Query(YuU s t bs tx msg fence first regions Frame Tables)).
Qed.
End QUu.
Module QT0.
Import Base Classical.
Import words.
Import panSem.
Import Qbo Qmi QY QZ.
Open Scope N_scope.
Definition YQJ(msg te a:word 64):=a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.
Lemma YhpD {F}(s t:state 64 F)msg te:Yg1 s msg te ->
(forall a,YQJ msg te a ->memory t a=memory s a) ->Yg1 t msg te.
Proof.
intros(Cap&Gap&Link&Zero)Keep;split;[exact Cap|split;[exact Gap|split]];unfold Yj in*;rewrite Keep;auto;unfold YQJ;auto.
Qed.
Lemma YhpE {F}(site route:state 64 F)ls msg te packet stop:
(Yj site msg 24=Word(n2w 0) ->Yg1 site msg te) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yj route msg 24=Word(n2w 0) ->Yg1 route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold Yj in Zero;rewrite Older in Zero by(rewrite Yq by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_&Gap&_).
apply(YhpD site route msg te E);intros a[->|[->| ->]];apply Older;rewrite Yq by lia;lia.
Qed.
Lemma YhpF {F}(s:state 64 F)msg te a:Yg1 s msg te ->YQJ msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros(Cap&Gap&_) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YhpG {F}(s:state 64 F)msg te:=Yg1 s msg te/\Yj s msg 104=Word(n2w 0).
Lemma YhpH {F}(s t:state 64 F)msg te:YhpG s msg te ->
(forall a,YQJ msg te a ->memory t a=memory s a) ->YhpG t msg te.
Proof.
intros(E&Code)Keep;split;[exact(YhpD s t msg te E Keep)|].
unfold Yj;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Code.
Qed.
End QT0.
Module QOm.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qjn QFE Qc0 Qcj Qas QbA Qae QY QZ QdB Qaq Qbo QaR QiI QbF QU Qad.
Open Scope N_scope.
Definition YhpI {F}(s:state 64 F)bs tx msg fence first owns:=exists key(extra:word 64->N->Prop),Yj s msg 32=Word key/\
Y7 s bs tx msg fence first(fun b len=>owns b len \/extra b len) /\
Yb6 20(fun b len=>owns b len \/extra b len)key.
Theorem YhpJ {F}(s t:state 64 F)bs tx msg fence first packet stop owns:88<=w2n msg ->Y9y s bs tx fence ->YelK s msg msg ->YaT s bs tx msg fence first owns ->table_heap_frame s t packet stop ->w2n packet+24<=w2n stop ->YhpI t bs tx msg fence first(Yah owns packet stop).
Proof.
intros Low(cold&added&Cb&Ct&Cready) (_&key&lo&hi&hp&warm&Cell&H&_&_&Lo&Size&End&Query&Cw&Separated)Tables Frame Growth.
destruct Tables as(h&os&fs&ws&P&Al&Max&Bl&Tx&Fence&After&Bound&Bs&Ts&B&T&W&Group&ND&Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
assert(Cold:os=cold).
{ apply(YuK s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(YuK s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(YuK s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun(b:word 64)(len:N)=>b=lo/\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:YaT s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A);split;[exact R|].
intros b len d size[O|(-> & ->)]Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(Yde s fence r d size(Cready r C)Seg);unfold YV;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len[O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as<-.
pose proof(Yd01 s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia)BG TG Dom Byte Keep)as G.
set(final:=fun b len=>Yah owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold Yj in*;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split.
+apply(YdY t bs tx msg fence first(Yah wide hp stop)final);[unfold final,Yah,wide;tauto|now apply YAE].
+destruct Query as(Fit&Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b&len&R&C);exists b,len;exact(conj(or_intror R)C)].
Qed.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QEx Qb3n Qkr QJ Qaf QT QN QbI Qvd Qab.
Definition Y1b {F}(s:state 64 F)bs tx msg fence first owns:=YerI s bs tx msg fence first owns/\
forall key,Ya s(strlit "addr")key ->Yj s msg 32=Word key.
Lemma YhpK {F}(s:state 64 F)bs tx msg fence first owns ls rt:code s=Yh ->Ya s(strlit "msg")msg ->YhpI s bs tx msg fence first owns ->QJ.entry_call s(strlit "account_deployable")YDS(Yi guestFn_account_deployable)ls rt ->Y1b(set_locals ls(dec_clock s))bs tx msg fence first owns.
Proof.
intros C Msg(key&extra&Cell&Rows&Query)(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(w& -> &Local&_).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read;
[injection Args as ->|discriminate Args].
destruct(YIK s(strlit "msg")32 w Read)as(ptr&Named&Value).
unfold Ya in Msg,Named;rewrite Msg in Named;injection Named as<-;rewrite Cell in Value;injection Value as<-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as<-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h&os&fs&ws&Hp&Al&Max&_).
exact(YFN s(set_locals ls(dec_clock s))bs tx msg fence first h h _
Rows Hp Hp Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)).
Qed.
Theorem YhpL {F}(site route:state 64 F)ls ptr bs tx msg fence first packet stop owns:code route=Yh ->owns bs 80 ->Y9y site bs tx fence ->YaT site bs tx msg fence first owns ->Yj site msg 24=Word ptr ->(ptr=n2w 0 ->YelK site msg msg) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->w2n packet+24<=w2n stop ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->forall loc rt,QJ.entry_call route(strlit "account_deployable")YDS(Yi guestFn_account_deployable)loc rt ->Y1b(set_locals loc(dec_clock route))bs tx msg fence first(Yah owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold Yj in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite Yq by(pose proof(w2n_lt packet);lia);lia).
unfold Yj in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h&os&fs&ws&_&_&_&Bl&Tx&Mt&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits bs 80 Bs).
exact(YhpK route bs tx msg fence first _ loc rt C Named(YhpJ site route bs tx msg fence first packet stop owns ltac:(lia)Cold(Key Eq)Tables SiteFrame Span)Enter).
Qed.
Import Qtn QDp.
Import Qac Qah.
Lemma YhpM {F}(s t:state 64 F)bs tx msg fence first owns:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YhpI s bs tx msg fence first owns ->YhpI t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key&extra&Field&Gr&Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h&os&fs&ws&H&A&Max&_).
exists key,extra;split;[unfold Yj;rewrite Mem;exact Field|split;[|exact Query]].
refine(YFN s t bs tx msg fence first h h _ Gr H _ A(conj(N.le_refl _)Max)_ _ Dom Byte _).
- unfold Yo;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition YhpN {F}(s:state 64 F)bs tx msg fence first owns:=Yvd s tx fence/\YhpI s bs tx msg fence first owns.
Lemma YhpO {F}(s t:state 64 F)bs tx msg fence first owns:Yl t=Yl s ->YhpN s bs tx msg fence first owns ->YhpN t bs tx msg fence first owns.
Proof.
intros E(S&K);split;[change(Yvd(Yl t)tx fence);now rewrite E|].
exact(YhpM s t bs tx msg fence first owns(f_equal(@Yy F)E)
(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)K).
Qed.
Import QT0 Qmi.
Lemma YhpP {F}(site route:state 64 F)ls ptr msg te packet stop:Yj site msg 24=Word ptr ->(ptr=n2w 0 ->YelK site msg msg) ->
(Yj site msg 24=Word(n2w 0) ->Yg1 site msg te) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yj route msg 24=Word(n2w 0) ->YhpG route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(YhpE site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->Yj route msg i=Yj site msg i).
{ intros i Bound;unfold Yj;apply(table_older_words _ _ _ _ Frame);rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End QOm.
Module QQO.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qjn QY QZ Qbo.
Open Scope N_scope.
Definition Yy7 {F}(s:state 64 F)msg:=forall key,Yj s msg 32=Word key ->aligned 3 key=true/\w2n msg+176<=w2n key.
Lemma YII {F}(s t:state 64 F)msg:Yj t msg 32=Yj s msg 32 ->Yy7 s msg ->Yy7 t msg.
Proof. intros Eq Before key At;apply Before;now rewrite<-Eq. Qed.
Lemma YhpQ {F}(site route:state 64 F)ls ptr msg packet stop:Yj site msg 24=Word ptr ->(ptr=n2w 0 ->YelK site msg msg) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yj route msg 24=Word(n2w 0) ->Yy7 route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->Yj route msg i=Yj site msg i).
{ intros i Bound;unfold Yj;apply(table_older_words _ _ _ _ Frame);rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_&k&lo&hi&hp&warm&Cell&H&Al&Floor&_).
apply(YII site route msg(Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as<-;auto.
Qed.
End QQO.
Module QcG5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbQT QcH QJ Qbu Qac Qbn QaU Qaf QaF QQ QG Qaa QT QN QU Qab.
Open Scope N_scope.
Definition YhpR:exp 64:=Var Local(strlit "child").
Definition YhpS:=match Yjr with Seq(If g _ _)_=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition YhpT:=YtH(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:Yjr=Seq(If YhpS(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Seq(set_ev YhpR)
(Dec(strlit "err")One(Const(n2w 0))
(Seq YDs(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return YhpR))))))panLang.Skip)
(Seq YhpT(panLang.Return YhpR)).
Proof. reflexivity. Qed.
Local Opaque evaluate Yjr YDs.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition YhpU(before after:state 64 F->Prop)(p:prog 64):=forall s r t,reached root start p s ->before s ->evaluate(p,s)=(r,t) ->YaX r ->after t.
Lemma scoped_seq A B C p q:YhpU A B p ->(forall s,B s ->C s) ->YhpU B C q ->YhpU A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as<- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl(A B C:state 64 F->Prop)k sh e q:
(forall s v,A s ->eval s e=Some v ->B(set_var k v s)) ->
(forall s t,Yl t=Yl s ->C s ->C t) ->YhpU B C q ->YhpU A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as<- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as<- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma YhpV A B g p q:YhpU A B p ->YhpU A B q ->YhpU A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E;
[exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma YhpW(A B:state 64 F->Prop)e:
(forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->YhpU A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[exact(Apply s v At Live V)|contradiction].
Qed.
Context(P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s/\Ya s(strlit "child")frame/\Ya s(strlit "msg")message.
Let active(s:state 64 F):=P s/\YF s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s/\Ya s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start YDs s ->active s ->Ya s(strlit "msg")message ->evaluate(YDs,s)=(r,t) ->YaX r ->active t.
Hypothesis restore:Yd0 root start P YhpT.
Lemma return_child_keeps_P:Yd0 root start P(panLang.Return YhpR).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _<-;match goal with|-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem YhpX:YhpU named P Yjr.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply YhpV.
- apply(scoped_decl named named P);[|exact same|].
+intros s v(Ps&Name&Msg)_;split;[exact(same s(set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold Ya in*;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
*apply YhpW;intros s v At(Ps&Name&Msg)E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold Ya in Name;rewrite Name in E;injection E as<-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold YF;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
*apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v((Ps&Ev) &Msg)_;split;[exact(conj(same s(set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At(A&Msg)E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply YhpW;intros s v At(Ps&_)_;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At(Ps&_)E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _<-;exact Ps.
Qed.
End Scope.
End QcG5.
Module QcG6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK QWn Qtn Qj0 Qkr Qjn Qb3D QbI QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YhpY:=Seq(YtH(strlit "mark_account_created")[Var Local(strlit "target")])
(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Local Abbreviation clear:= (YtH(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear YhpY)).
Lemma YhpZ {F} mark target(u s:state 64 F)key sh f args b:mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
child_run(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.
Lemma Yhpa {F} mark target(u s:state 64 F)key sh e b:mark(Dec key sh e b)=false ->caller_path mark target u(Dec key sh e b)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.
Theorem Yhpb {F}(en site:state 64 F)msg tx fence:mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->caller_path(Yn9(strlit "process_message"))Ye5 site creation_body en ->exists z,reached creation_body en YhpY z/\
caller_path(Yn9(strlit "process_message"))Ye5 site YhpY z/\
Yy z=Yy en/\memaddrs z=memaddrs en/\be z=be en/\
forall key,Yj en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=Yn9(strlit "process_message"))in*.
destruct(YhpZ mk Ye5 site en(strlit "snapshot")One(strlit "state_snapshot") []target_decl eq_refl Path)as(p&ls&rt&value&mid& (vs&Args&Look&Tick) &Snap&Step&DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in*.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
rewrite(proj1 M)in Look.
pose proof(YbV 10(strlit "state_snapshot")eq_refl vs p ls rt Look(set_locals ls(dec_clock en))mid _(proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D&_&B&_).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v/\One=shape_of v/\caller_path mk Ye5 site(Seq clear YhpY)(set_var(strlit "target")v d)).
{ exact(Yhpa _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(Yfh v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear YhpY)caller)by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qjn.YvJ _ _ mk Ye5 site _ _ caller Rc SeqPath eq_refl)as(z&Clear&Rest&Rz).
destruct(Y58 caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yi guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YDo en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YPy(set_locals env(dec_clock caller))fin v Md(Y8Q _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1&_&B1&_).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YIK d(strlit "msg")32 w Read)as(ptr&Named&ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as<-.
change(Yj mid msg 32=Word w)in ReadCell;unfold Yj in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yj en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as<-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcG6.
Module QcG7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QDp Qb3p Qb35 QTJ QWY QcN QaR QiI QiL QaA Qaq QaW QaQ Qas QcK Qbq Qay Qeb QaB QaH Qaw Qb3n QT QN QG QQ Qab Qac Qaf QU Qar QbF QY QZ Qae.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem Yhpc {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YerI s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
(Yvd s tx fence ->Yvd t tx fence) /\reg t/\forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybn s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(YdZ 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(YdZ 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply Ypj in Tail;subst t.
destruct(Ylk s mid 56 "addr" tx(Yx stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 56=Word(Yx stored)).
{ change(Yj(Yl en)tx 56=Word(Yx stored));rewrite Entry;exact(proj2 Slot). }
destruct(Yer9 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
spec(Yx stored)key(n2w 1)value wide(fun b len R=>or_introl(Base b len R))Me(Ygb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr&Catalog) &Words).
split.
{ intro Old.
assert(Seed:Yvd en tx fence).
{ change(Yvd(Yl en)tx fence);now rewrite Entry. }
assert(G:Y7 en bs tx msg fence first wide).
{ exact(proj1(Ygb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->Yj fin tx off=Yj en tx off).
{ intros off Hi;unfold Yj;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0&os&fs&ws0&_&_&_&_&Fit&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
change(Yvd(Yl mid)tx fence);rewrite Exit;split.
- exact(YerM en fin bs tx msg fence first wide false spec(Yx stored)key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj1 Seed) (Preserve 32 ltac:(lia))).
-
exact(Yeon en fin bs tx msg fence first wide false spec(Yx stored)key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(Ygb fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(YdY fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End QcG7.
Module QcG8.
Import QY Qjn.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcG6 Qtn QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(Yn9(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yjr).
Proof. reflexivity. Qed.
Lemma Yhpd {F}(s:state 64 F)p ls rt msg:code s=Yh ->Ya s(strlit "msg")msg ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg.
Proof.
intros C Msg(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Msg in V;destruct(FLOOKUP(locals s)(strlit "child"))as[kid|]in V;[injection V as<-|discriminate V].
assert(Fn:FLOOKUP Yh(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yi guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;reflexivity|discriminate L].
Qed.
Section Return.
Context {F:Type}(entry last:state 64 F)(v:panSem.v 64)(P:state 64 F->Prop).
Local Abbreviation root:=creation_body.
Hypotheses(M:mapped entry)(Run:evaluate(root,entry)=(Some(panSem.Return v),last)).
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:YhR entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,YN q(strlit "state_restore")args ->YcF root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,Ya entry(strlit "msg")msg ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->YN q(strlit "create_finish")args ->reached root entry q s ->P s ->QaF.YF s child ->YH child ->QJ.entry_call s(strlit "create_finish")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z.
Hypothesis placed:forall s t fr,reached root entry Ycj s ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr.
Local Opaque evaluate Yh Yjr YDs.
Lemma Yhpe args:Yd0 root entry P(YtH(strlit "state_restore")args).
Proof.
refine(YZR root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[YtH YeN local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Theorem Yhpf msg tx fence(Q:state 64 F->Prop):Ya entry(strlit "msg")msg ->storage_before entry tx fence ->
(forall s t,mapped s ->Yy s=Yy entry ->memaddrs s=memaddrs entry ->be s=be entry ->(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t/\Q t) ->
(forall s t,reached root entry(YtH(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->evaluate(YtH(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) ->
(forall s ls rt fr mid,caller_path(Yn9(strlit "process_message"))Ye5 s root entry ->reached root entry Ye5 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->evaluate(Ycj,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(YgK _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s&end_&Path&At&Slots&Eval).
destruct(Yhpb entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjn.YvJ root entry _ Ye5 s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute(move entry z M Data Dom Byte Initial))as(Pm&Key).
destruct(Qjn.YvJ root entry _ Ye5 s _ Ye5 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3D.YSE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(YjU _ _ _ _ _ Path _ _ Eval)as(u&U&Close);rewrite Run in U;injection U as<-.
destruct(YRv _ _ _ _ _ root entry s end_ v At Eval)as(vs&p&ls&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y0n _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry YDs x ->P x/\QaF.YF x fr ->Ya x(strlit "msg")msg ->evaluate(YDs,x)=(r,out) ->YaX r ->P out/\QaF.YF out fr).
{ apply Yg8W;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> &Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg(Yhpd u p ls0 rt0 msg(YP _ _(proj1 M)_ _ Visit)Bound Enter0)Here Visit Previous Active(placed _ _ _ Inside Child)Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(YhpX root entry P fr msg M same ev_write Catch(Yhpe[Var Local(strlit "snapshot")])en _ last_ InTail(conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End QcG8.
Module QcG9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QcN QaR Qbo Qae QbP Qab QQ QG.
Open Scope N_scope.
 
Theorem Yhpg {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Ybs(set_global(strlit "ev")v s)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(YgM s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold Yo;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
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
Import Ast.
Import SourceSemantics Parameters.
Import QbQT QU Qtn QcG8 QcN QiL QaR QbG Qav Qai QAl QQ QG QcH Qae QJ Qbu Qah Qac Qab Qaa QaV Qaf Qao QcR QcG9 Qbo QaU QT QN Qap Qad QDp QbEC Qaq QY.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhph f:=forall en z v,reached body entry f en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yvd en tx fence ->evaluate(f,en)=(Some(panSem.Return v),z) ->reg z/\forall a,watch a ->memory z a=memory en a.
Definition Yhpi:=forall en z v,reached body entry(Yi guestFn_get_account)en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yvd en tx fence ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return v),z) ->Yvd z tx fence/\ reg z/\forall a,watch a ->memory z a=memory en a.
Definition Yhpj(Q:state 64 F->Prop):=let f:=Yi guestFn_modify_state_commit in forall en z v,reached body entry f en ->
(forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->Yvd en tx fence ->evaluate(f,en)=(Some(panSem.Return v),z) ->Q z/\reg z/\forall a,watch a ->memory z a=memory en a.
Theorem Yhpk(Q:state 64 F->Prop):
(forall s t,Yl t=Yl s ->Q s ->Q t) ->mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->Yvd entry tx fence ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yhpi ->Yhpj Q ->Q last/\reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(YfXJ entry last ret(fun s=>Yvd s tx fence/\P s) (fun s=>Q s/\P s)M(conj Cold(conj Init(fun _ _=>eq_refl)))_ _ _ _ _ _ Run).
- intros s t E(C&R);split;[change(Yvd(Yl t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E(Q0&Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg(C&R&W)Ev;destruct(Read en z v At Arg R C Ev)as(C0&Final&Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros pre updated h top At(C&R&W)Frame Names.
split;[exact(Yeor pre updated bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(YgM pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg(C&R&W)Ev;destruct(Commit en z v At Arg R C Ev)as(Qend&Final&Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.
End Nonce.
End QcGA.
Module QcGB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QWY QcN QaR QiI QiL QaA Qaq QaW QaQ Qas QcK Qbq Qay Qeb QaB QaH Qaw Qb3n QT QN QG QQ Qab Qac Qaf QU Qar QbF QY QZ Qae QDp QcG6 QOm Qj0 QbQT QcG7 QbI Qvd QJ Qah.
Import extra.
Import QcGA QbEC Qaa QJ QdB.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_increment_nonce).
Definition Yhpl {F}(s:state 64 F)bs tx msg fence first owns:=
(exists key,Ya s(strlit "target")key/\Yj s msg 32=Word key) /\
YhpI s bs tx msg fence first owns/\Yvd s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition Yhpm:=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in
reached QcH.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Yb6 20 wide key ->reg en wide ->Yvd en tx fence ->Yhpi en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\
Yhph en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(Yi guestFn_modify_state_commit).
Definition Yhpn(Q:state 64 F->Prop):=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in
reached QcH.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Yb6 20 wide key ->reg en wide ->Yvd en tx fence ->Yhpi en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\
Yhpj en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem Yhpo(s t:state 64 F)(Q:state 64 F->Prop):
(forall u v,Yl v=Yl u ->Q u ->Q v) ->let call:=YtH(strlit "increment_nonce")[Var Local(strlit "target")]in
mapped s ->reached QcH.creation_body entry call s ->lower<=clock t ->Yhpl s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yhpn Q ->evaluate(call,s)=(None,t) ->Q t/\reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as<-.
destruct(Y58 s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(Ygb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcH.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read&Commit).
destruct(Yhpk en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ
M Execute Ren Cold(or_introl Owned)Room Before Read Commit)as(Qend&Final&Keep).
pose proof(Ygb fin(set_locals(locals s)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
split;[exact(FrameQ fin(set_locals(locals s)fin)eq_refl Qend)|split];[exact(conj(YdY _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.
Theorem Yhpp(s t:state 64 F):let call:=YtH(strlit "increment_nonce")[Var Local(strlit "target")]in
mapped s ->reached QcH.creation_body entry call s ->lower<=clock t ->Yhpl s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yhpm ->evaluate(call,s)=(None,t) ->reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(Yhpo s t(fun _=>True) (fun _ _ _ _=>Logic.I)M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End QcGB.
Module QcGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qbn QOx QbQO QbQV QbQW QcGB QbQT QY QU Qtn QcG8 QcN QiL QaR QbG Qav Qai QAl QQ QG QcH Qae QJ Qbu Qah Qac Qab Qaa QaV Qaf Qao QcR QcG9 Qbo QaU QT QN Qap Qad.
Open Scope N_scope.
Import Qb8a.
Local Example finish_body:YnD(strlit "create_finish")=Yi guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import QaN Qdm QaK.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhpq:=forall s ls rt child z,caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->reached creation_body entry Ye5 s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycj ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycj,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition Yhpr:=forall q args s child ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args child ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yaf r ->lower<=clock z ->reg call ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition Yhps:=Yhpq/\Yhpr.
Definition Yhpt(call:state 64 F)ptr:=exists finish install last val,reached creation_body entry(Yi guestFn_create_finish)finish/\
reached(Yi guestFn_create_finish)finish YDR install/\
evaluate(YDR,install)=(Some(panSem.Return val),last) /\
reached YDR install(Yi guestFn_set_code)call/\
Yo install ptr/\Yf3Z install call ptr/\Ya install(strlit "msg")msg/\
w2n msg+176<=w2n ptr/\forall a,watch a ->memory install a=memory entry a.
Definition Yhpu:=Yhps/\
(forall site fin hp len value,reached creation_body entry(Yi guestFn_set_code)site ->Yhpt site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->evaluate(Yi guestFn_set_code,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site ->reg fin/\forall a,watch a ->memory fin a=memory site a).
Theorem Yhpv last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YhR entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry QaK.Ycj s ->evaluate(QaK.Ycj,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr) ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->
(forall(s t:state 64 F),mapped s ->Yy s=Yy entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->Yhpl t bs tx msg fence first owns/\reg t/\forall a,watch a ->memory t a=memory s a) ->Yhpm entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->Yhpu ->reg entry ->reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce((Process&Restore) &Install)Init.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(Yhpf entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>Yhpl s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s v Ms(R&W);split;[exact(Yhpg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At(R&W)Enter E Flow.
pose proof(YbN creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)
(Ygb s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt&Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yi guestFn_create_finish).
{ rewrite(YDT _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in*.
pose proof(YbN creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+destruct(Yg8a P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)as(len&site&done_&Path&Narg&Small&MsgSlot&Act&ExecInit&Exec&Close).
apply Close;pose proof(Yn _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_/\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yg8G site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)Owned Room Before Narg Small _ Exec I(proj1 ExecInit)).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex.
pose proof(Yn _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaO _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
refine(Install x fin hp len v AtSet _ Code Len Small Range Ex ltac:(lia)Rx).
exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj _(proj2 ExecInit))))))))).
- unfold Ya;rewrite MsgSlot;exact BoundMsg.
- pose proof(proj1(proj1 ExecInit))as(h&os&fs&ws0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as<-;pose proof(Bounds packet bytes Owned);lia. }
exact(conj(proj1 R)(fun a K=>eq_trans(proj2 R a K)(proj2 ExecInit a K))).
+change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg8f P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Rs&Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key&Rt&Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key(Rs&Old)Eval;pose proof(YaO _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Yhpp entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t(path_mapped _ _ _ _ M At)At ltac:(lia)Key Rs Owned Room Before Nonce Eval)as(Rt&Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name(R&W)Ev.
pose proof(YbN creation_body entry Ye5 s(strlit "process_message") [Var Local(strlit "msg")]Ycj ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)
(Ygb s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)W)as(Rt&Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End QcGC.
Module QcGD.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QDp Qb3p QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE Q9l QOv QdN Qbu.
Theorem creation_read_cold_return(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YU4 body ->YeN Ylr(phrase_tree_check YTa Y7e 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->Yvd en tx fence ->Yvd mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
refine(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before
body Checked(fun s=>Yvd s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
refine(Yeop s z bs tx msg fence first owns(proj1 Reg)Protect Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)_).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(YerO body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(Yn _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ Visit)as Code.
refine(Yeop x z bs tx msg fence first owns(proj1 Reg)Protect Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YjW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDL x z a v Code);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=Yi guestFn_account_deployable in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->Yer2 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch ->registered en ->Yvd en tx fence ->Yvd mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return(Yi guestFn_account_deployable)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_introl eq_refl)deployable_body_checked).
Qed.
End QcGD.
Module QcGE.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QAl QbG Qav Qb3n Q1W Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import QDp QcGD QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE QdN Q9l QOv Qah QaH Qbu.
Local Abbreviation getter:=(Yi guestFn_get_account).
Example nonce_getter_checked:YeN Ylr(phrase_tree_check YTa Y7e 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->reg en ->Yvd en tx fence ->Yvd mid tx fence/\reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))_ Init Cold).
split;[exact(Y7a getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YjW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDL x z a v C);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcGE.
Module QcGF.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QAl QbG Qav Qb3n Q1W Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import QDp QcGD QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE QdN Q9l QOv Qah QaH Qbu.
Local Abbreviation getter:=(Yi guestFn_get_account).
Import QcGE Q1W.
Local Abbreviation pre_getter:=(Yi guestFn_get_pre_state_account).
Import QdN QOv Q1W.
Local Example pre_getter_checked:YeN Ylr(phrase_tree_check YTa Y7e 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y7a body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror reader)Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(Yn _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YjW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDL x z a v C);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem Yhpw body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->reg en ->reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))
(fun a W=>proj2(Range a W))body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True)mid val
ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I)Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.
Theorem Yhpx input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->reg en ->reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof. apply(Yhpw getter(or_introl eq_refl)). Qed.
End QcGF.
Module QcGG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOx QcN QiL QaR QQ QG Qae QJ Qac QU Qbo QaU QT QN Qad.
Open Scope N_scope.
Import QbA8 Qb3K QbF QbP.
Import alignment.
Theorem Yhpy {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:let reg:=fun st extra=>Ybs st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in
mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->Yo t top ->aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n Yz ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->reg t(Yah owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark&old&fresh&warm&Ptr&A&Max&_).
unfold Yo in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as<-.
 
set(u:=set_memory(fun a=>if w2n a<? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(Yeq4 false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A(conj(N.le_refl _)Max)L F0 Ix(fun _ _=>eq_refl)eq_refl eq_refl _).
intros a Above End;change((if w2n a<? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(Y6k u t bs tx msg fence first hp top owns _ _(proj1 Iu)H T Al ltac:(lia)
(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dom Byte _).
+intros b len[B|[-> ->]];[now left|right;lia].
+intros a End;change(memory t a=(if w2n a<? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(Yeq4 false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al
ltac:(lia)L F0 Ix Names Dom Byte Mem)).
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
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qbn QOx QbQO QbQV QbQW QcGB QbQT QY QU Qtn QcG8 QcN QiL QaR QbG Qav Qai QAl QQ QG QcH Qae QJ Qbu Qah Qac Qab Qaa QaV Qaf Qao QcR QcG9 Qbo QaU QT QN Qap Qad.
Open Scope N_scope.
Import Qjn QcGC QcGG Q6C QHM Q19 Qan QiI QbF.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Yhpz:=Yhps entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch/\
forall call site fin hp ptr len value,reached creation_body entry(Yi guestFn_set_code)call ->Yhpt entry msg watch call ptr ->reached(Yi guestFn_set_code)call YiJ site ->Yo call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->let top:=Yab hp(n2w 32)in
w2n hp+32<=w2n top ->Yo site top ->evaluate(YiJ,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yah owns hp top) ->reg fin(Yah owns hp top) /\forall a,watch a ->memory fin a=memory site a.
Theorem Yhq0 start:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->
(forall a,watch a ->w2n YG<=w2n a/\w2n a+8<=w2n packet) ->Yhpz ->Yhpu entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches(Other&Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(Yn _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yfsy call fin hp len _ _ _ value Mc Ptr Max Len(Yft1 start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yab hp(n2w 32))in*.
assert(Group:reg site(Yah owns hp top)).
{ refine(Yhpy call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(Ylx _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group)as((Gr&Cat) &Keep).
split.
- refine(Ygb last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(YdY last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
End QcGH.
Module QcGI.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yo s hp/\YPt s tx hp.
Import QbKx Qdz.
End QcGI.
Module QYS.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb0A Qew Qbe Qah QaH Qaa QT Qaf Qab QQ QN QJ Qac.
Local Abbreviation destroy:= (Yi guestFn_destroy_storage).
Local Abbreviation mark:= (Yi guestFn_htab_set).
Local Abbreviation make_key:= (Yi guestFn_sk_make).
Local Abbreviation del:= (Yi guestFn_jdel).
Local Opaque evaluate Yh guestAst arithmetic_reader Yi.
Theorem Yhq1 {F}(en t:state 64 F)(P:state 64 F->Prop)ret:mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) ->
(forall s z,Yl z=Yl s ->P s ->P z) ->
(forall s z,mapped s ->Yy z=Yy s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=mark \/b=make_key \/b=del) ->reached destroy en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control&Mark&Make&Delete).
assert(Calls:Yxj destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v(Yl v)eq_refl).
pose proof(Lift(Yl u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
exact(Same u v(path_mapped _ _ _ _ M Visit)
(@YbV F 10 f Pure vs body ls sh Lookup u v _(YP _ _(proj1 M)_ _ Visit)Eval)D B Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Mark in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step mark u v value(or_introl eq_refl)Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Make in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step make_key u v value(or_intror(or_introl eq_refl))Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Delete in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step del u v value(or_intror(or_intror eq_refl))Visit Eval Iu). }
apply(Lift(Yl t)t eq_refl).
exact(YLL destroy en P(proj1 M)(fun _=>false)destroy_callee Calls
ltac:(intros p No;discriminate No)destroy Control en t _(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl Start)).
Qed.
End QYS.
Module QcGJ.
Import QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Import Qar QPm Qys QaR Qb89 Qb8A Qb8B QCw Qkt Ql5 Qo0 QkS Qez QtD Qk4 QbP.
Local Opaque Yh evaluate.
Import QiG Qm0.
Theorem Yhq2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Y7 s bs tx msg fence first owns ->Ymf s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s tx spec r ->Ybd s hp r ->YCU s r) ->Y7 t bs tx msg fence first owns/\Ymf t bs pl rows n bo arr tx log buf cell dir floor packet bytes/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(Yf2G s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&Gap).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Yvz s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Yvz s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybn s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yx r))by(congruence).
destruct(Yf2I s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp)ret M Dir(YeFY _ _ _ _ _ _ _ Dir(N.le_refl _)) (Sep r I)I Name Ready Apart Live ArgR Run)as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YYI t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd60 s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXt s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(YlA s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:Yc1 t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd50 s t hp reg(old++pre)r post Group Unique Dom Byte(YvN s t r hp ret Live(proj1 M)ArgR Run)New)). }
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(YiG _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact GroupT|split].
*exact(Yf2H s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
*exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
Qed.
End QcGJ.
Module QcGK.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import QbKx Qdz QbKy Qb8R Qb8S QcGJ Qo0 Qb00 Qn0 Qbh QcN Qbo QiI.
Local Abbreviation del:=(Yi guestFn_jdel).
Theorem Yhq3 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->Yf38 s dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->reg s ->evaluate(del,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Proof.
intros base reg M Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Ali&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len B;apply Base;now left).
assert(Tables:Yao s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YdY s bs tx msg fence first owns _ Cover(proj1 R))).
destruct(Yecw del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia)J Cap Tab Key(reached_root _ _)Run)as[Early|(en&last&v&At&Del&Frame&_&Arg&_&Fields&_&hp&top&H&Next&Al&Span&Bs&Txs&Acc&Ix&Dom&Byte&Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R(Base _ _(or_intror(conj eq_refl eq_refl)))Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
assert(Older:Yxo s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log YJ)by(apply Cover;left;left;unfold Ybq;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm[<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(YerQ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(YfsX s en bs tx msg fence first owns h top spec dst log(proj1 R)H Next(proj1 Span)Own Spec Slot Linked Dom Byte Older)as Link.
destruct(Yhq2 en last bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns spec dst v Cover(proj1 Ren)(proj2 Ren)Spec Mut Field(path_mapped _ _ _ _ M At)Arg Del)as(G&C&Words).
+intros _ h0 row H0((_&Sel) &_)Ready;exact(Link _ row H0 ltac:(congruence)Ready).
+split;[exact(Ygb last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_&_&Hi);destruct Cell;lia|exact Away].
Qed.
End QcGK.
Module Q38.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QcN.
Theorem Yhq4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:mapped s ->Ybs s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(p=buf/\len=64 \/p=YE bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->Ybs t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YV b n p len ->YB b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(Yzp s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YV;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yhx s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yhx s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YB b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:Ycx parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcM t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Yps s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YCc s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YZ r b k ->YB b k a ->memory t a=memory s a) ->YaB t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(YfL s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Yde s hp index b k Ready S);lia. }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YkI;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YB;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
Qed.
End Q38.
Module QYI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb09 QbLf Qcl QT QU QQ QN QJ Qaa Qaf QbF Qaq Qab QWY QgJ Qaz QaA QaR QcN QiG Qar QaQ QaW QY QaH QZ Qb3 Qa3 QaP QgK Qad.
Open Scope N_scope.
Local Abbreviation destroy:= (Yi guestFn_destroy_storage).
Local Abbreviation mark:= (Yi guestFn_htab_set).
Lemma reached_mark_key {F}(en s:state 64 F)key:code en=Yh ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=dimword 64 ->reached destroy en mark s ->Ya s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qb09.storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Yf2 ProofBatch0074.Qb09.YedH(fun _=>false)ProofBatch0074.Qb09.is_set
Decl Parents destroy en s mark M Root Off At Mark)as(p&u&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(Yfud en u p args key ls rt M Buf Fit Path Called Entry).
Qed.
Theorem Yhq5 {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let key:=YE bs in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped en ->(forall b len,base b len ->owns b len) ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->reg t/\forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply QgJ.active_key_region).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&Bounds).
destruct(Bounds key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(Y07 en s tx(proj1 M)At Ts)as(dst&k&_&Cell&T&K&V).
pose proof(reached_mark_key en s key(proj1 M)Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(Yer9 false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key(n2w 1)ret owns Cover(path_mapped _ _ _ _ M At)Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24[8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YB;rewrite(YnA key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End QYI.
Module QcGL.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import QbKz Qb8R QKZ Qdz QaV.
Open Scope N_scope.
Import QYS QcGK Q38 QYI QgJ QgK QSL QdI Qbb.
Local Abbreviation mark:=(Yi guestFn_htab_set).
Local Abbreviation make_key:=(Yi guestFn_sk_make).
Local Abbreviation del:=(Yi guestFn_jdel).
Theorem Yhq6 {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)ret:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
let key:=YE bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->
(forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->Ybt en log ->YbO bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 ->
(forall u v value tab,reached clear_storage en del u ->Yj u tx 32=Word tab ->reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->Yf38 u tab) ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch(J&Cap)Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QgJ.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlR;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len/\YB b len a).
{ intros a[W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold YB;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+YJ))by(intros a[W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s/\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(Yhq1 en t P ret Map Run _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s z E(R&W);split;[exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte(R&W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YgM s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval(R&W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym9 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+destruct(Yhq5 en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Yjw u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*exact(Yhq4 u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End)))Low ltac:(lia)OwnKey G D B Cells).
*intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+destruct(YXD en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(unfold Yj;rewrite(W _(or_intror eq_refl));exact Slot).
assert(Names:Ybt u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(Yhq3 u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field(Links u v value tab At Field R Eval ltac:(lia))Tab Arg R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C(Outside a Wa))(W a Wa))].
Qed.
End QcGL.
Module QcGM.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8 QiG Qb2y QcN Qb30 QDp QTJ Qab Qac QZX Qb3p QWY QiL Qb3q QFQ QFt Qi5 Qtn QdB QbF QZ Qad.
Import panLang.
Import QZi Qbe Qew QCI QWn Qah Qbo QZ.
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation jset:=(Yi guestFn_jset).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import QbKz Qb8R QKZ Qdz QaV.
Open Scope N_scope.
Import QcGJ Qb8S QiI Qaxb Qaar QdR Qfw Qjn.
Local Abbreviation undo:=(Yi guestFn_state_restore).
Local Abbreviation insert:=(Yi guestFn_htab_set).
Local Abbreviation del:=(Yi guestFn_htab_del).
Local Example undo_control:checked_frame_control Yd5Y YeMv undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate Yh guestAst Yi.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhq7(body:prog 64)(u:state 64 F):=exists spec tab,List.In spec tx_rows/\~List.In(record_offset spec)[8;24;40;56] /\
Yj u tx(record_offset spec)=Word tab/\Ya u(strlit "t")tab/\Yf38 u tab/\
(body=insert ->exists key value(wide:word64->N->Prop),Ya u(strlit "key")key/\Ya u(strlit "value")value/\
(forall b len,owns b len ->wide b len) /\Y7 u bs tx msg fence first wide/\Yb6(record_key_size spec)wide key).
Definition Yhq8:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->Yhq7 body u \/ (reg v/\forall a,watch a ->memory v a=memory u a).
Theorem Yhq9 t ret:mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->Yhq8 ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(R&W);split;[exact(Ygb s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:Yxj undo en P YeMv).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold YeMv in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L(Yi guestFn_htab_set);auto.
- lookup_merge_table_body L(Yi guestFn_htab_del);auto. }
destruct(Lift(Yl u)u eq_refl Iu)as(R&W).
apply(Lift v(Yl v)eq_refl).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv&Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec&tab&S&Mut&Slot&Tab&Links&Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key&value&wide&K&V&Inc&Group&Fit&Words).
destruct(Yf3B false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide(fun b len B=>Inc _ _(Base _ _ B))Mu(conj Group(proj2 R))S Mut Links Slot Fit Words Tab K V Ev)as(_& (Gw&C) &Cells).
split;[exact(conj(YdY v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(Yhq2 u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val(fun b len B=>Base _ _(or_introl B)) (proj1 R)(proj2 R)S Mut Slot Mu Tab Ev)as(G&C&Cells).
+intros _ h row H((_&Field) &_)Ready;exact(Links _ row H ltac:(congruence)Ready).
+split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,Yd5Y p=true ->YFD undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift(Yl u)u eq_refl Iu)as(R&W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as<- <-;try exact Iu.
apply(Lift _(Yl _)eq_refl);split;[|exact W].
eapply YgM with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift(Yl t)t eq_refl).
exact(YLL undo en P(proj1 M)Yd5Y YeMv Calls Assign undo undo_control en t _(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End QcGM.
Module QcGN.
Import QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaF Qbn QOx QbQO QbQV QbQW QcGB QbQT QY QU Qtn QcG8 QcN QiL QaR QbG Qav Qai QAl QQ QG QcH Qae QJ Qbu Qah Qac Qab Qaa QaV Qaf Qao QcR QcG9 Qbo QaU QT QN Qap Qad.
Open Scope N_scope.
Import Qjn QcGC QcGG Q6C QHM Q19 Qan QiI QbF.
Import alignment.
Import QZJ QaQ QcGH QcGI QbLG QaW Qb8R QbKz QWY Qar Qdz QaD QdB Qb3 QaA Qaq Qab QcGL Qaz Qb7 QcGM QadP QdT QHa Qam.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(Ybs s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Y5a:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(Yi guestFn_state_restore).
Definition YhqA:=forall q args s ls rt rv z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args undo ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->Yhq8 call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem YhqB:mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n/\YB b n a) ->YhqA ->forall q args s body ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->reg call owns ->reg z owns/\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yh(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcD s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdED call z rv Eq Ev)as ->.
exact(conj(Ygb call(empty_locals call)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(Yhq9 call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv
Ms Base Room Covered(Replay q args s ls rt rv z At Here Enter Ev Time R Ne)R Ev Time).
Qed.
Definition YhqC(process:Prop):=
(process/\YhqA) /\
forall call site hash ptr len,reached creation_body entry(Yi guestFn_set_code)call ->Yhpt entry msg watch call ptr ->reached(Yi guestFn_set_code)call YiJ site ->Yo call hash ->Ya site(strlit "h")hash ->aligned 3 hash ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yz ->let top:=Yab hash(n2w 32)in let wide:=Yah owns hash top in
w2n hash+32<=w2n top ->Yo site top ->
(forall x fin v tab desc,reached YiJ site(Yi guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->reg x wide ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Yf38 x tab) /\
(forall x fin v key,reached YiJ site(Yi guestFn_modify_state_commit)x ->Ya x(strlit "addr")key ->Yb6 20 wide key ->reg x wide ->evaluate(Yi guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
(forall u z value tab,reached(Yi guestFn_modify_state_commit)x(Yi guestFn_jset)u ->Yj u tx 16=Word tab ->reg u wide ->evaluate(Yi guestFn_jset,u)=(Some(panSem.Return value),z) ->lower<=clock z ->Yf38 u tab) /\
(forall u z value,reached(Yi guestFn_modify_state_commit)x(Yi guestFn_destroy_storage)u ->reg u wide ->evaluate(Yi guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->lower<=clock z ->forall d last rv tab,reached(Yi guestFn_destroy_storage)u(Yi guestFn_jdel)d ->Yj d tx 32=Word tab ->reg d wide ->evaluate(Yi guestFn_jdel,d)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yf38 d tab)).
Definition YhqD:=YhqC(Yhpq entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YhqE:mapped entry ->
(forall b n,Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->Ybt entry log ->YbO bs tx log bo arr floor ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall a,watch a ->exists b n,owns b n/\YB b n a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->
(forall(extra:word 64->N->Prop)x fin key v,(forall b n,owns b n ->extra b n) ->reached creation_body entry(Yi guestFn_get_account)x ->Ya x(strlit "addr")key ->Yb6 20 extra key ->reg x extra ->evaluate(Yi guestFn_get_account,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->reg fin extra/\forall a,watch a ->memory fin a=memory x a) ->
(forall u,reached creation_body entry(Yi guestFn_destroy_storage)u ->installed_key_address u) ->w2n(YE bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->watch(msg+n2w 32)%w ->(exists key,Yj entry msg 32=Word key/\Yb6 20 owns key) ->YhqD ->Yhpz entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg(key&AtEntry&OwnedKey) ((Process&Replay) &Writers);split.
{ split;[exact Process|].
exact(YhqB M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=Yah owns hash top).
set(P:=fun x:state 64 F=>reg x wide/\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong&Account).
assert(Address:Ya call(strlit "addr")key).
{ destruct Origin as(finish&install&last&rv&_&_&_&_&_& (m&k&AtInstall&Address&Field) &Message&FloorMsg&Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as<-.
specialize(Field ltac:(rewrite Yq by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yj in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as<-;exact Address. }
assert(Query:Yb6 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(Yfsu site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init(fun _ _=>eq_refl))).
- intros x y E(R&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys(R&W);split.
+refine(YgM x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot(R&Prev)Run.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:Yf38 x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:Yb6 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YYp hash top hash 32 Al(Ylx _ _) (N.le_refl _)Fit a W). }
pose proof(YlU creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
destruct(YfsY x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y5a tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y5a;cbn[List.In];tauto)ltac:(unfold Y5a;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)S Q Tab Key Val R Run)as(Rt&Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b&n&O&Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K(R&Prev)Run;pose proof(YaO _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:Ya x(strlit "addr")key)by(apply K;unfold Ya;rewrite Addr;exact Address).
assert(Keep:reg out wide/\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v(fun b n O=>or_introl O)
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln&Clear).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit))as To.
pose proof(YlU creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
refine(Yhji x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW).
+intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(Yn _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(YlU creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)AtU J)as Ju.
refine(Yhq6 u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room _ Away Scratch Ju Geo Buf0 KeyEnd(Clear u z rv ClearAt Ru ClearRun ClearTime)Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Writers.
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
Import QcGB QcN QaR QY Qtn QQ QG QcH Qdm QaN QJ Qah Qac Qab Qaa Qaf Qbo QU Qae QbQT QN QT Qad QcG6 Qjn Qb3D.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem YhqF(s:state 64 F)(Q:state 64 F->Prop):mapped entry ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->caller_path(Yn9(strlit "process_message"))Ye5 s creation_body entry ->lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall x y,Yl y=Yl x ->Q x ->Q y) ->
(forall(u z:state 64 F),mapped u ->Yy u=Yy entry ->memaddrs u=memaddrs entry ->be u=be entry ->
(forall key,Yj entry msg 32=Word key ->Ya u(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->reg u ->Yhpl z bs tx msg fence first owns/\reg z) ->Yhpn entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(Yhpb entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ _ z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(YgM entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr
ltac:(now rewrite Gl)ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute Rz)as(Key&Reg).
destruct(Qjn.YvJ creation_body entry _ Ye5 s _ Ye5 marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3D.YSE _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(Yhpo entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
marked s Q Frame(path_mapped _ _ _ _ M AtMark)AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma YhqG(Q:state 64 F->Prop):Yhpn entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->Yhpm entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End QcGO.
Module QcGP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qtn QDp Qb35 QTJ QWY QcN QaR QiI QiL QaA Qaq QaW QaQ Qas QcK Qbq Qay Qeb QaB QaH Qaw Qb3n QT QN QG QQ Qab Qac Qaf QU Qar QbF QY QZ Qae QcG6 QOm Qj0 QbQT QcG7 QbI Qvd QJ Qah.
Import extra.
Open Scope N_scope.
Theorem YhqH {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>Ybs u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YhpI en bs tx msg fence first owns ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
(Yvd en tx fence ->Yvd t tx fence) /\
(exists key,Ya t(strlit "target")key/\Yj t msg 32=Word key) /\YhpI t bs tx msg fence first owns/\reg t/\forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(YhpM en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yj in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y58 s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yh(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yi guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(Ygb s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:Y7 call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YFN s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:YerI call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(YdY call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(Yhpc call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute)as(Account&Final&Keep).
set(out:=set_locals(locals s)fin).
pose proof(Ygb fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
pose proof Group as(h&os&fs&ws0&Ptr&_&_&_&_&Fm&Mf&_).
assert(FinalCell:Yj out msg 32=Word key).
{ unfold Yj;change(memory fin(msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(Yvd fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(Yvd s tx fence);destruct Old as(Storage&Row);split.
- apply(YDo en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(YU0 en s tx fence Row Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(YdY out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End QcGP.
Module QcGQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV Q5R Qb5T Qb5r Qyi Qb5q QcW Qde QaC Qb5s Qb5x Qb5u Qb4F QoF Qf5.
Theorem YhqI {F}(s t:state 64 F)rv k
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped s ->YAy s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->source_work YI driver s=Some k ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->k<=99+YexV/\Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory x a=memory s a).
change(k<=99+YexV/\P t).
apply(Yexd s t rv k P M Ready Run Work).
- intros x y E(Rx&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root(Rx&W).
destruct(Yesx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry&Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body(Re&W).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybh en)by(change(Ybh(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(YtI en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
destruct(YetF en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Me Ptr Owned Room Before Dom Byte Keys(fun p B=>Words p ltac:(lia))Re)as(Rz&Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End QcGQ.
Module QcGR.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QAl QbG Qav Qb3n Q1W Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import QDp QcGD QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE QdN Q9l QOv Qah QaH Qbu.
Local Abbreviation getter:=(Yi guestFn_get_account).
Import QcGE Q1W.
Local Abbreviation pre_getter:=(Yi guestFn_get_pre_state_account).
Import QdN QOv Qdj QcGF Qb3n Q1W Qax QjO QaU Qaq QaH QZp QzI QaQ Qas Qbq Qa9 QaI QaW Qbd Qbs Qgg Qc6 QwG QcR QZ9 QbI0 QaF3 Qc7 QbK8 Qno QbD.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(YaG root_read_marker pre_member)(functions guestAst)=true/\
excludes_site root_read_marker pre_member pre_getter=true/\root_read_marker(Yi guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhqJ {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:YU4 root ->mapped en ->reached root en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
Y7 call bs tx msg fence first owns ->scratchStart<=w2n a ->evaluate(body,call)=(r,z) ->Yaf r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call(hp&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&Bs&Ts&Bl&Tx&W&Group&_)High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YbN root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YerH root en call Source(proj1 M)Inside)as(field&holder&dst&key&Choice&Fields).
refine(Yd7L call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[YDU YUy]in Fields;destruct Fields as(G&_&Slot&_).
- rewrite Ts in G;injection G as<-.
destruct(Ybn call tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&it&post&Eq& (_&Field) &_).
change(Yj call tx 8=Word(Yx it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as<-.
destruct(Ybn call bs _ old YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre&it&post&Eq& (_&Field) &_).
change(Yj call bs 72=Word(Yx it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.
Local Example pre_read_plan:YeN Ylr(phrase_tree_check YTa Y7e 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower pre_getter en msg packet ->reached QG.entry_call start YaY depth ->reached YaY depth pre_getter en ->Yd8 cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yer3 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(YfqK input ctxt s0 k x z v a D(Yn _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(YhqJ en x z pre_getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_intror eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+pose proof(Yn _ _ _ _ _ _ Read Site)as Rw;destruct(Y24 depth x cap(YP _ _(proj1 M)_ _ Depth)Order Rw)as(fp&sp&Fp&Sp&Lim).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&_).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ye0g input ctxt s0 k x z v nib a h sp lower D(Yn _ _ _ _ _ _ Root Site)High Ptr Max Sp ltac:(lia)U P Cut Bound Above Ev);exact Prior).
change(w2n Yz<=w2n a)in High;pose proof(proj1 Init)as(top&_&_&_&_&_&HMax&Bst&Txf&Fenc&Msf&E&_);lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaU _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
End QcGR.
Module QcGS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbI0 Qmz Qix Qc7 Qkp Qi3 QkV QTE QJ QN QT Qax Qcy Qdu Qco Qag QjO.
Open Scope N_scope.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Example getter_scratch_checker:excludes_site YDc neutral getter=true/\check_live false getter=true/\Yqq getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhqK {F}(en st:state 64 F)cap:code en=Yh ->Yd8 cap(globals en) ->reached getter en after_block_read st ->Yd8 cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(YdBS getter en st cap after_block_read YTa witness_outside_arena_writers
C Stable Live Safe Order At eq_refl).
Qed.
Theorem YhqL {F}(en st:state 64 F)cap rv:code en=Yh ->Yd8 cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->Yd8 cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(YY7 getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition YhqM:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))YhqM.
Definition YhqN:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&keeps_key key getter_member getter)YhqN=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhqO {F}(en st:state 64 F)r key:code en=Yh ->List.In key YhqN ->evaluate(getter,en)=(r,st) ->FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _)getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed&Base).
exact(Yar key getter_member Closed(getter,en)C Base _ _ Run).
Qed.
End QcGS.
Module QcGT.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QAl QbG Qav Qb3n Q1W Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import QDp QcGD QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE QdN Q9l QOv Qah QaH Qbu.
Local Abbreviation getter:=(Yi guestFn_get_account).
Import QcGE Q1W.
Local Abbreviation pre_getter:=(Yi guestFn_get_pre_state_account).
Import QdN QOv Qdj QcGF Qb3n Q1W Qax QjO QaU Qaq QaH QZp QzI QaQ Qas Qbq Qa9 QaI QaW Qbd Qbs Qgg Qc6 QwG QcR QZ9 QbI0 QaF3 Qc7 QbK8 Qno QbD.
Import Parameters.
Import QcGR QAZ QdG.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(YaG root_read_marker pre_member)(functions guestAst)=true/\
excludes_site root_read_marker pre_member getter=true/\root_read_marker(Yi guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qaqc.
Theorem YhqP input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->Yd8(w2n a)(globals x)) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yer3 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(YfqK input ctxt s0 k x z v a D(Yn _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(YhqJ en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+destruct(Order x Site)as(fp&sp&Fp&Sp&Range).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ye0g input ctxt s0 k x z v nib a h sp lower D(Yn _ _ _ _ _ _ Root Site)High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yz<=w2n a)in High;lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaU _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
Theorem YhqQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start prologue parent ->reached prologue parent getter en ->Yd8(w2n a)(globals parent) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(YhqP input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin(Yn _ _ _ _ _ _ Depth Read)
(fun x At=>Ye0h parent x(w2n a)(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth)Order(Yn _ _ _ _ _ _ Read At))High Run Time Room Sub Addr Operand Init).
Qed.
End QcGT.
Module Q3Y.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QAl QbG Qav Qb3n Q1W Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import QDp QcGD QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE QdN Q9l QOv Qah QaH Qbu.
Local Abbreviation getter:=(Yi guestFn_get_account).
Import QcGE Q1W.
Local Abbreviation pre_getter:=(Yi guestFn_get_pre_state_account).
Import QdN QOv Qdj QcGF Qb3n Q1W Qax QjO QaU Qaq QaH QZp QzI QaQ Qas Qbq Qa9 QaI QaW Qbd Qbs Qgg Qc6 QwG QcR QZ9 QbI0 QaF3 Qc7 QbK8 Qno QbD.
Import Parameters.
Import QcGR QAZ QdG QcGS QcGT QOq Qk1 Qce QdZ QaF Qac Qap.
Theorem YhqR input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->YH ev ->w2n rec+104<=w2n ev ->Ya5 en ev rec ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yb6 20 owns key ->Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ya5 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Ce.
pose proof St as(Ev&Cur&Empty&Stack).
pose proof Stack as(b&h&c&fp&top&_&_&_&_&_&_&_&Top&Fp&Lo&Ord&Hi).
assert(Ord0:Yd8(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>YhqO en mid _ key Ce I Run).
split;[unfold YF in*;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w&E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(YfBP en mid ev Stack).
+intros a Field;pose proof(proj2(Yevg ev rec a Fr Gap Field))as Above.
assert(Order:Yd8(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(YhqP input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>YhqK en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+destruct(YhqL en mid _ val Ce Ord0 Run)as(fp1&sp1&Fp1&Sp1&Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as<-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End Q3Y.
Module QcGU.
Import QN Qam QZ QY.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QAl QbG Qav Qb3n Q1W Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import QDp QcGD QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE QdN Q9l QOv Qah QaH Qbu.
Local Abbreviation getter:=(Yi guestFn_get_account).
Import QcGE Q1W.
Local Abbreviation pre_getter:=(Yi guestFn_get_pre_state_account).
Import QdN QOv Qdj QcGF Qb3n Q1W Qax QjO QaU Qaq QaH QZp QzI QaQ Qas Qbq Qa9 QaI QaW Qbd Qbs Qgg Qc6 QwG QcR QZ9 QbI0 QaF3 Qc7 QbK8 Qno QbD.
Import Parameters.
Import QcGR QAZ QdG QcGS QcGT QOq Qk1 Qce QdZ QaF Qac Qap.
Import Q3Y RegisteredStackPhrase.
Theorem YhqS input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)root site:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower root site msg packet ->reached QG.entry_call start root site ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->forall en mid val key ev rec origin,reached root site getter en ->YH ev ->w2n rec+104<=w2n ev ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->Ya en(strlit "addr")key ->Yb6 20 owns key ->let observed:=YetH origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in
observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed(R&St&W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Site))))))). }
pose proof(Yn _ _ _ _ _ _ Root Site)as At.
destruct(Yhpx input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key
D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1&W1).
pose proof(YhqR input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec
D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End QcGU.
Module QcGV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QMs QPW Qx9 QbG QU QJ QQ Qat FrameIterationWork QaK QZ Qap Qce Qaa Qbu QaM Qcw QY Qfe QXv QaJ.
Import QaF Qac QN QT Qab Qaj QcP Qam.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhqT input ctxt s0 k s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start preparation s ->YF s child ->Yj s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yd9G start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(Yez input ctxt s0 k _ _ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k _ _ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof(Yez input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
destruct(YbV2 op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Em Ev Cur K Arg Run)as(fp&sp&fr&rec&base&_&_&_&Named&_&_&_&_&_&_&Height&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Named in Active.
injection Active as<-;change(Yj(Yl s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End QcGV.
Module RegisteredDispatchFrame.
Import QaU Qbk Qsk QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcr QcN Q5R QaJ FrameIterationWork Qap QQ Qce QoF Q9J Q9K QMT QtV Q9Y Qad Qae Qbo Qaa Qao QaA QY Qac.
Import Qb4C Qb4E QG QJ Qab QaR QiL QaI QbP.
Open Scope N_scope.
Import Qb4F QEL QeF Qe0 Qei QZ Qbn Qah.
Import RegisteredStackPhrase Qat QaE QBF Qe5 Q9c QdH QaJ Qde QwG.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (YetH origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YhqU s t op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall z r,evaluate(dispatcher,YaZ s op)=(r,z) ->Yaf r ->observe z) ->evaluate(YA,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=YaZ s op)in*.
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply registered_stack_frame with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz) &Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YWw entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YtI entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YetF z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Mz Ptr Owned Room Before Dom Byte Keys(fun p B=>Wu p ltac:(lia))R)as(R1&W1).
eapply registered_stack_frame with(s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.
Module QcGW.
Import panLang.
Import QU QN QT Qil Qam QaU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcr QcN Q5R QaJ FrameIterationWork Qap QQ Qce QoF Q9J Q9K QMT QtV Q9Y Qad Qae Qbo Qaa Qao QaA QY Qac.
Import Qb4C Qb4E QG QJ Qab QaR QiL QaI QbP.
Open Scope N_scope.
Import Qb4F QEL QeF Qe0 Qei QZ Qbn Qah.
Import RegisteredStackPhrase Qat QaE QBF Qe5 Q9c QdH QaJ Qde QwG.
Import RegisteredDispatchFrame QbSS QI8 QbEv Qacl Qbk QJ Qaf.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (YetH origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YhqV s t current target:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->eval s Yaq=Some(ValWord(n2w 71)) ->w2n current+40<=scratchStart ->Yj s ev 112=Word current ->Yj s current 32=Word target ->
(forall x u v,reached YA s(Yi guestFn_get_account)x ->Ya x(strlit "addr")target ->observe x ->evaluate(Yi guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->observe s ->evaluate(YA,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(YiN YA s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=YaZ s(n2w 71))in*.
eapply YhqU;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct YahP as(cost&Route).
pose proof(YdAL YA s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye3t en fin(n2w 71)YgFu(Yi guestFn_op_selfbalance)r observe(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
(ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgFu(@nil(panSem.v 64))=Some(Yi guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached YA s(Yi guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(Yfb5 _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St&_);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros;eapply YetI;eassumption.
- eapply registered_stack_frame with(s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End QcGW.
Module QcGX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qcr QcN Q5R QaJ FrameIterationWork Qap QQ Qce QoF Q9J Q9K QMT QtV Q9Y Qad Qae Qbo Qaa Qao QaA QY Qac.
Import Qb4C Qb4E QG QJ Qab QaR QiL QaI QbP.
Open Scope N_scope.
Theorem YhqW {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped initial ->reached QG.entry_call initial YA a ->YetD initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x,watch x ->w2n pl<=w2n x/\w2n x+8<=w2n packet) ->eval a Yaq=Some(ValWord(n2w 74)) ->Ycl a ->evaluate(YA,a)=(None,b) ->Ybs a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Ybs b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
(forall x,watch x ->memory b x=memory a x) /\Ycl b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch(ev&rec&Fr&Small&Gap&Stack)Call Reg.
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(YetE initial a b ev rec(w2n pl)M Site Words ltac:(lia)Fetch Fr Small Gap Stack Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
- refine(Yet8 a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl)
(path_mapped _ _ _ _ M Site)Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L&Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End QcGX.
Module QcGY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qhr Qb59 QUJ Q9e Q5R QQ QY Qac Qap QP2.
Open Scope N_scope.
Theorem YhqX {F}(s t:state 64 F)exn
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Yev9 s ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(YwS,s)=(None,t) ->Yesw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(ev&rec&Empty&Ev&Cur&Fr&Low&Gap)Err Call.
destruct(Ydgl s t exn(proj1 M)Err Call)as(err&ls&u&rv&_&Arg&Body&End).
destruct(YevI(set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys&Words).
refine(YevJ YwS s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal(@globals 64 F)End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Words a Bound).
Qed.
End QcGY.
Module QcGZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV QbG Q9Z Q7w Q0s QPa QbU QbX Qhy Qnr Ql3 QcR QMF Q5R Q9e QP2 QoD Qab Qao Qbu Qbn Qk1 Qbg.
Import QOw Q90 QbQX Q7S Q7z QAv QdT.
Import extra.
Import Q91 Q76.
Local Definition YhqY f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match Yz1 f with finish_other=>YhqY f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YhqZ f:finish_allow f=true ->Yz1 f=finish_other ->YhqY f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change(match Yz1 f with finish_other=>YhqY f|_=>true end=true)in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yesw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Yhqa(root:prog 64)(start:state 64 F)lower:=forall q args s body ls rt r z,reached root start q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->step call z.
Definition Yhqb(x call:state 64 F)parent:=exists child hp,Ya call(strlit "child")child/\w2n child+280<=w2n parent/\Yo call hp/\
YfDs x call bs tx msg dir hp parent owns watch.
Definition Yhqc(x call z:state 64 F)f(args:list(exp 64))lower(r:option(result 64)) :=if bool_decide(f=strlit "set_retdata")then
reg call ->exists ev,YF x ev/\YH ev/\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->Yg8D bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)else if bool_decide(f=strlit "state_restore")then True
else if bool_decide(f=strlit "create_finish")then reg call ->
(exists child,YF call child/\YH child) /\
(forall ret,r=Some(panSem.Return ret) ->Yg8g call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YIp(memory call)child 168 264/\YIp(memory call)child 176 272) ->reg call ->Yg8i call bs tx dir msg fence first owns watch
else if bool_decide(f=strlit "incorporate_child_on_success")then reg call ->exists parent,YF call parent/\YH parent/\
(~Yevd call parent ->~Yhqb x call parent ->YfDj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)else True.
Definition Yhqd(en:state 64 F)lower:=
(forall site f args x body ls rt r z,finish_allow f=true ->reached Qcv.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->Yz1 f<>finish_free ->match Yz1 f with finish_other=>Yhqc x call z f args lower r|_=>reg call ->YOH x f args end) /\
(forall de dv x r z,Yedd(panLang.Store de dv)=true ->reached Qcv.finish_body en(panLang.Store de dv)x ->evaluate(panLang.Store de dv,x)=(r,z) ->YaX r ->lower<=clock z ->reg x ->exists ev,YF x ev/\YH ev).
Theorem Yhqe(initial en z:state 64 F)r lower:mapped initial ->reached QG.entry_call initial Qcv.finish_body en ->mapped en ->Ybh en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->Yhqa Qcv.finish_body en lower ->Yhqd en lower ->evaluate(Qcv.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Before Restore(Calls&Stores)Run Flow Cut Init.
set(G:=fun x:state 64 F=>reg x/\forall a,watch a ->memory x a=memory en a).
set(P:=fun x:state 64 F=>exists y,mapped y/\G y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(H:table_heap_frame y x h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(YgM y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx&W);destruct(S Rx)as(Ry&Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qcv.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaO _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:Yd0 Qcv.finish_body en P Qcv.finish_body).
{ refine(Yedi Qcv.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yy F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(YevJ _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(YevJ _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out(Time _ _ _ _ At E)(proj1(Get x Px)))as(ev&Ev&Fr).
destruct(YqU _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[Yedd]in H;destruct(Yju de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YV0 _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydir _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YCn _ _ _ _ _ _ _ Write).
rewrite(YdAm x de k ev dst Off Ev Dst);cbn;split;[apply(Yqj ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YQ _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YOH x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(Yz1 f)eqn:Kind.
- left;unfold YOH;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- right;specialize(Site ltac:(discriminate));unfold Yhqc in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child&Active&Placed) &Publish).
assert(B:body=Yi guestFn_create_finish)by(rewrite(YDT _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(Yg8h(set_locals ls(dec_clock x))lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y child o Mx Owned Room Before Active Placed Publish Body End(Time _ _ _ _ Inside Body)AtCall).
+destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(YhqZ f Pick Kind)as Name;unfold YhqY in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent&Active&Placed&Writes).
destruct(classic(Yevd(set_locals ls(dec_clock x))parent))as[Empty|Nonempty].
- destruct(YcD x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yi guestFn_incorporate_child_on_success)by(rewrite(YDT _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(YevJ _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(proj1(Yeve(set_locals ls(dec_clock x))y parent rv Mx Active Placed Empty Body))Body).
- assert(B:body=Yi guestFn_incorporate_child_on_success)by(rewrite(YDT _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
pose proof(Yn _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(Yhqb x(set_locals ls(dec_clock x))parent))as[Live|Remaining].
+destruct Live as(child&hp&Name&Gap&Ptr&Geometry).
destruct(YcD x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
pose proof(YfDr initial x site args body ls rt M0(Yn _ _ _ _ _ _ Root At)Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(YfDt x(set_locals ls(dec_clock x))bs tx msg dir hp parent owns watch y child rv
pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name
Ptr Ptr Geometry Present Body)as(Post&Words&Capacity);exact(conj Post Words).
+exact(YfDf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter(YfDk bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach(Writes Nonempty Remaining))Body End(Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(YcD x y(strlit "rollback_child_access")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yi guestFn_rollback_child_access)by(rewrite(YDT _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(YevJ _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(YevU(set_locals ls(dec_clock x))y child rv Mx Ch Ac St Body)Body).
*intros AtCall;exact(Yg8j(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y rv Mx(Site Different AtCall)Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev&Active&Placed&Reuse).
refine(Yg8F bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o ev Mx Owned Room Before Active Placed(YqU _ _ _ _ _ At EmptyAtEntry)Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(QarJ.Ye4h x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg8E bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(YevJ body(set_locals ls(dec_clock x))y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(YevN x y f args body ls rt o Mx(YqU _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl)))Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End QcGZ.
Module QcGa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb59 Q9e Q5R QiL QaR QcN Qaa QaJ FrameIterationWork Qbk Qat QaE QiX Qe5 QJ Qac Qah QaU Qap QQ QG QU.
Open Scope N_scope.
Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yesw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Yhqf(s:state 64 F)(byte:word 8)lower:=let entry:=YaZ s(w2w byte)in
forall steps leaf,YfU(w2w byte)dispatcher=Some(steps,Some leaf) ->forall res z,evaluate(leaf,entry)=(res,z) ->Yaf res ->lower<=clock z ->reg entry ->reg z/\(forall a,watch a ->memory z a=memory entry a) /\
(forall exn,res=Some(Exception(strlit "EvmErr")exn) ->Yev9 z).
Theorem Yhqg(s t:state 64 F)(byte:word 8)lower:eval s Yaq=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yhqf s byte lower ->evaluate(YA,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=YaZ s(w2w byte))in*.
assert(In:List.In(N.to_nat(w2n byte))YzK)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaEY in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(YfU(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(YkY _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
assert(Re:reg en)by exact(Ygb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t(w2w byte)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End&Words&_).
split;[exact(Ygb z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz&Words&Layout).
destruct(Layout exn eq_refl)as(ev&rec&Empty&Ev&Cur&Fr&Low&Gap).
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(e:=set_locals ls(dec_clock caught))in*.
pose proof(YevI e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(Ygb z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(YevJ _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru&Older).
split;[exact(Ygb u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End QcGa.
Module QcGb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QhU QdY QoR QmY Qa0 FrameIterationWork QU QaK QbZ QQ Qpq QT QN Qeh QL2 Qat.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybu,s)=(None,t) ->exists ep,evaluate(QdY.epilogue_call,s)=(None,ep) /\
(evaluate(Yo9,ep)=(None,t) \/ (eval ep YkZ=Some(ValWord(n2w 0)) /\evaluate(YfN,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If Yzc YGY panLang.Skip,s)=(None,t))in Run.
assert(On:eval s Yzc=Some(ValWord(n2w 1)))by(cbn[Yzc Ybu YU Yi guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(Ya3 _ _ _ _ Run)as(x&Skip&Tail);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya3 _ _ _ _ Tail)as(ep&Epi&Choose);exists ep;split;[exact Epi|].
unfold YUY in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep YkZ)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End QcGb.
Module QkN.
Import RegisteredStackPhrase QcGW QdB Qce.
Import QcGX Qb4E QoG Qa8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba FrameIterationWork Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIq QdY Qwj QoR Qaa Qhr QmY Qa0 QhU Qeh QL2 Qpq Qw4 Qak Q73 Qrg Qag Qe8 QaY Qcv QaU QzX Qmu QcN QiL QaR Qbo Qae Qad QaV Q5R Q9e QcGY QcGZ Qb59 QcGa Qcr Qb4F Qr2 Qb5T Qb8n Q0s QbG.
Lemma Yhqh {F}(s:state 64 F):Ya s(strlit "done")(n2w 1) ->reached Ybu s QdY.epilogue_call s.
Proof.
intros Done.
assert(On:eval s Yzc=Some(ValWord(n2w 1)))by(cbn[Yzc Ybu YU Yi guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybu s YGY s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If Yzc YGY panLang.Skip)s YGY s);exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import QcGb.
Lemma done_finish_branches {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybu,s)=(None,t) ->exists ep,evaluate(QdY.epilogue_call,s)=(None,ep) /\
(evaluate(Yo9,ep)=(None,t) \/ (eval ep YkZ=Some(ValWord(n2w 0)) /\evaluate(YfN,ep)=(None,t))).
Proof. apply QcGb.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:= (Yesw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Yhqi(s:state 64 F)lower:=
(forall en res z,reached Ybu s Qcv.finish_body en ->Yaf res ->evaluate(Qcv.finish_body,en)=(res,z) ->lower<=clock z ->Yhqd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\
(forall h last exn,reached Ybu s YwS h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->evaluate(YwS,h)=(None,last) ->lower<=clock last ->reg h ->YevL h).
Definition Ym2(a:state 64 F):=forall ev,YF a ev ->exists current target,w2n current+40<=scratchStart/\Yj a ev 112=Word current/\
Yj a current 32=Word target/\Yb6 20 owns target.
Definition Yhqj(s:state 64 F)lower:=forall en mid val key ev rec origin,reached driver s(Yi guestFn_get_account)en ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->Ya en(strlit "addr")key ->Yb6 20 owns key ->let observed:=YetH origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in
observed en ->observed mid.
Definition Yhqk(s:state 64 F)lower:=
(forall a b,reached driver s Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->lower<=clock b ->forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->eval ep YkZ=Some(ValWord(n2w 0)) ->evaluate(YfN,ep)=(None,b) ->reg a ->Ycl a ->Yhqi a lower/\
(Ya b(strlit "go")(n2w 0) \/Ycl b)) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->lower<=clock b ->
~YeK a op ->w2n op<>74 ->(w2n op=71 ->~Ym2 a) ->Yy a<>Yy s ->(forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\
(Ybj a ev 16=0 ->w2n op=71)) ->reg a ->Ycl a ->Yhqf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower/\Ycl b).
Theorem Yhql(initial s t:state 64 F)rv lower:mapped initial ->reached QG.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YetD initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall a,watch a ->w2n pl<=w2n a) ->Yhqj s lower ->Ym2 s ->(forall ev,YF s ev ->Ybj s ev 16=0) ->Ycl s ->Yhqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->Yhqk s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore(Finish&Dispatch)Init.
set(G:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step(R&W);destruct(Step R)as(End&Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(Yesv s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E(R&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&warm&H&Al&Max&_) &_) &_);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(YetG x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch(path_mapped _ _ _ _ M At)H Owned Room Before Ex Keys Words).
- intros a b At Done E Time(Ga&Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(QdY.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y/\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(Yf4G a ep Q lower(proj1 Ma)_ _ Epi TimeEp(conj Ra(fun _ _=>eq_refl))).
+intros x y Same(Rx&W);split;[exact(Ygb x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+intros q args x body ls rt v z Visit Here Enter call Eval Tz(Rc&W).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _(Yhqh a Done)Visit))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Rc)as(Rz&Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep&Epi& [Exit|(Kind&Arm)]).
{ split;[|left;exact(YbMN ep b Exit)].
apply(Pass ep b(Yesx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep b(YQ _ _ _ _ Epi Ma)Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm(proj1 Ga)Sa)as((Child&Handler) &Next).
assert(EmptyA:Ybh a)by(destruct Sa as(ev&rec&Fr&Low&Gap&Ev&Cur&Empty&_);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(Yesz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time(conj(fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(Yhqe bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
initial en z r lower M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (YqU _ _ _ _ _ Here EmptyA)Owned Room Before(fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ)Body Flow TimeZ).
-
intros h last exn Here Err Call TimeH Rh.
exact(YhqX h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch(path_mapped _ _ _ _ Ma Here)Owned Room Before(YevM h(YqU _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh))Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time(Ga&Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(YhqW initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M0(Yn _ _ _ _ _ _ Root At)Blob Prefix Owned PlLow Floor Arr(fun x X=>conj(WatchLow x X)(Before x X))Fetch Sa E(proj1 Ga))as(Rb&W&Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71/\Ym2 a))as[(Byte&Identified)|Missing].
{ destruct Sa as(ev&rec&Fr&Small&Gap&St).
destruct(Identified ev(proj1 St))as(current&target&Fit&Link&Field&Query).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(YhqV a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b current target(path_mapped _ _ _ _ M At)Fr Small Gap Owned Room Before Fetch Fit Link Field(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a(Yn _ _ _ _ _ _ At Here)Fr Gap Body
ltac:(pose proof(YaO _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T))Addr Query Obs)
(conj(proj1 Ga)(conj St(fun _ _=>eq_refl)))E)as(Rb&Sb&W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,YF a ev ->Yt1(w2w op)<=Ybj a ev 16/\(Ybj a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(Yest a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:Yy a<>Yy s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YF a ev ->YF s ev)by(unfold YF;now rewrite Gl).
destruct Sa as(ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybj,Yj;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yj in*;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto)Changed Operands(proj1 Ga)Sa)as(Leaf&Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(Yhqg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b op lower Fetch(path_mapped _ _ _ _ M At)Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End QkN.
Module QcGc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo Qvd Q75 QaR QiG Qys QbP QQ QN QT Qgx QFP QQM Qeg Qap QZ QbD Qaq.
Open Scope N_scope.
Import QcN Qah QbM0 Qac QaV Qbu Qao QcR QJ Qaf Qaa Qfb QdT Qam Qab Qae Qad QU.
Import panProps.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Example Yhqm:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeH(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh.
Theorem Yhqn {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop) (Q:state 64 F->Prop)lower ret:let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg u ->Q u ->reg v/\Q v/\forall a,watch a ->memory v a=memory u a) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\Q t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x/\Q x/\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y/\P y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz).
{ intros x(y&My& ((Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yo;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu(Ru&Qu&Words)Frame High Names Ix;split;[exact(YgM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
split;[exact(Preserve u v h top Mu Ru Frame High Qu)|].
pose proof(proj1 Ru)as(h0&os&fs&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Frame)as H;pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Words a A)|pose proof(Before a A);pose proof(Fits _ _ Owned);lia]. }
assert(Extract:forall x,R x ->P x).
{ intros x(y&My&Py&Data&Dom&Byte).
destruct(Heap y(Intro y My Py))as(h&Ptr&Al&Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|intros a _;now rewrite Mem|now rewrite G|now rewrite G]. }
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y&My&Py&D&B&E);exists y;exact(conj My(conj Py(conj(eq_trans Data D)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Reg&Q0&W).
pose proof(YaO _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites b u v value Kind At Ex ltac:(lia)Reg Q0)as(End&Qend&Move).
apply(Intro v(YQ _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact(conj End(conj Qend(fun a A=>eq_trans(Move a A)(W a A)))). }
apply(Extract t);refine(Yfvf en t R ret M(Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl))))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y _ args body ls rt r C(proj2 Yhqm)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 Yhqm)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbN _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End QcGc.
Module QcGd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY QT QU QQ Qab QdG Q4w Qah Qaf Qao QJ QN.
Import QzQ Qnq.
Local Opaque evaluate Yh.
Local Example prologue_move_decl:exists amount,FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(Yi guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Local Lemma Yhqo {F}(s:state 64 F)msg off value:Ya s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(Ybe _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.
Theorem Yhqp {F}(p x:state 64 F)q args body ls rt ev msg from dst:mapped p ->reached prologue p q x ->YN q(strlit "move_ether")args ->FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->Yj p ev 112=Word msg ->Yj p msg 16=Word from ->Yj p msg 32=Word dst ->entry_call x(strlit "move_ether")args body ls rt ->body=Yi guestFn_move_ether/\Ya(set_locals ls(dec_clock x))(strlit "sender")from/\
Ya(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ydch p x q _ msg(proj1 M)At Here(YW1 _ _ _ Ev Dom Link))as Named.
pose proof(Ydcc p x q args(proj1 M)At Here)as Eq;subst args.
destruct prologue_move_decl as(amount&Decl).
destruct(Ydl x _ _ _ _ _ _ _ _ 0%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w&_&S&_).
destruct(Ydl x _ _ _ _ _ _ _ _ 1%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w' &_&T&_).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(Y8j p x q _ body ls rt ev msg from dst M At Here Ev Dom Link
ltac:(rewrite D;exact(Yhqo x msg 16 w Named S))Src
ltac:(rewrite D;exact(Yhqo x msg 32 w' Named T))Dst Enter)as(B&_&H).
exact(conj B H).
Qed.
End QcGd.
Module QcGe.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QcGC QaV QAl QbG Qav Qb3n Q1W QSv Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import Qbs QDp Qb3p QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE Q9l QOv QdN Qbu Qb3o QZi QTJ Qas Qa3.
Local Opaque evaluate Yh guestAst.
Lemma YUd {F}(s t:state 64 F)bs tx msg fence first owns h:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s h ->commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->storage_before t tx fence/\YPt t tx h.
Proof.
intros R Low Ptr(Storage&bound&Hb&Acct)Dom Byte Ts Keep.
pose proof R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_).
unfold Yo in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
split.
- refine(YDo s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(YerL s t bs tx msg fence first owns h R Low ltac:(lia)Acct Dom Byte Keep).
Qed.
Lemma Yhqq {F}(s:state 64 F)tx h top:YPt s tx h ->w2n h<=w2n top ->YPt s tx top.
Proof.
intros(r&Slot&L&Wd&Wide&Live)Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(YfL s s h top _ _ _(table_lanes r)_ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YOz {F}(s z:state 64 F)bs tx msg fence first owns h top:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(YUd s z bs tx msg fence first owns h R Protect(table_heap_before _ _ _ _ Frame)Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)
(fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0&Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(Yhqq z tx h top Acct(proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.
Theorem regular_account_read(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YU4 body ->YeN Ylr(phrase_tree_check YTa Y7e 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb6 20 owns key) ->Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto. }
refine(Yer4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before
body Checked(fun s=>commit_rows s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(YOz s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R(S&h&Ptr&A).
destruct(YerN body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YOo z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(Yn _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YP _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YPt z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YOo z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YUd x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YjW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YDL x z a v Code);[|exact Ev].
apply(YD1 input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcGe.
Module QcGf.
Import Qbs.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QAl QbG Qav Qb3n Q1W Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import QDp QcGD QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE QdN Q9l QOv Qah QaH Qbu.
Local Abbreviation getter:=(Yi guestFn_get_account).
Import QcGE Q1W QcGe QKZ QZi QcGF QcGc QZJ QcGL Q1Y QCI QbLq Qdz QaD Qaz QY Qb8R QgJ QN.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Opaque evaluate Yh guestAst.
Theorem Yhqr input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop) (high:word64->Prop)en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len/\YB b len a) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yb6 20 owns sender ->Yb6 20 owns recipient ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->Ybt en log ->YbO bs tx log bo arr floor ->
(forall a,high a ->scratchStart<=w2n a) ->
(forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->Ya u(strlit "addr")key ->Yb6 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->forall a,high a ->memory v a=memory u a) ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\(commit_rows t tx fence/\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ym9 en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->Ybt u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto).
refine(Yhqn en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch(fun s=>commit_rows s tx fence/\forall a,high a ->memory s a=memory en a)lower ret
ltac:(intros s z h top _ R Frame Upper(C&W);split;[exact(YOz s z bs tx msg fence first owns h top(proj1 R)Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])Me(conj InitialRows(fun _ _=>eq_refl))Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))_ Run Cut).
intros b u v value[->| ->]At Body Time Reg(Rows&Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key/\Yb6 20 owns key).
{ destruct(YRG en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root At)Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O(Yn _ _ _ _ _ _ Root At)Body Time Room(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,Ya u(strlit "addr")key/\Yb6 20 owns key).
{ destruct(YNd en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand);destruct Geo as(BL&LB&BA&AT&AF);destruct(J _ u At)as(Ju&Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&Bt&Tf&Fm&Mf&End&_).
change(w2n h<=scratchStart)in Max;lia. }
destruct(YfsP u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value(path_mapped _ _ _ _ Me At)Addr Operand Sub Room(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)ltac:(intros a[W|A];[exact(Away a W)|pose proof(High a A);lia])BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End QcGf.
Module QcGg.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qix Qgw QT Qax QaT Qcl QmV Qbj QcU QQ QaK QfR Qai Qcw Qac Qah Qaf Qao QJ QcP Qb4 QbE QN QG Qj1 Qau.
Open Scope N_scope.
Local Abbreviation Yj1:= (Yi guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
|_=>false end.
Local Definition startup_call_mark p:=Yb5y(strlit "frame_start")p.
Definition Yhqs(p:prog 64) :=match p with|Seq a(panLang.Return(Const w))=>Yb5y(strlit "frame_start")a&&bool_decide(w=n2w 0)
|_=>false end.
Local Definition startup_tail_mark p:=Yb61 p||Yhqs p.
Local Example startup_origins_checked:YzL startup_body_mark YlH startup_name/\
YzL startup_call_mark startup_tail_mark YlH/\
excludes_site(YhY startup_body_mark YlH)(fun _=>true)QG.entry_call=true/\
excludes_site(YhY startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\
startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:List.forallb startup_call_mark(YeY invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark Yj1=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:Yhqs p=true ->p=Qgw.YXe.
Proof.
unfold Yhqs;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb62 in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.
Local Opaque Yh evaluate.
Theorem Yhqt {F}(start entry:state 64 F):code start=Yh ->reached QG.entry_call start Yj1 entry ->exists caller,Yl entry=Yl caller/\
(reached QG.entry_call start Yce caller \/reached QG.entry_call start Qgw.YXe caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Yf2 _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc4 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb62 in Exact.
change(p=start_call)in Exact;subst p.
destruct(Yf2 _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb65 in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call YuM)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qgw.YXe in InTail.
inversion InTail;subst;exact Path.
Qed.
Local Example startup_arena_observed:forallb(YaG startup_body_mark Yl4)(functions guestAst)=true/\
forallb(YaG startup_body_mark Yjn)(functions guestAst)=true/\
excludes_site startup_body_mark Yjn Yf3=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhqu {F}(start entry:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yj1 entry ->lower<=clock entry ->Y8 entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A&I&M).
exact(YkO startup_body_mark start entry Yj1 lower
A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End QcGg.
Module QcGh.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qag Qci QoJ Qdu Qaf Qao QJ Qaa QN SiteTracker QG.
Open Scope N_scope.
Local Definition mentions mark p:=List.existsb mark(Qci.callees p).
Local Opaque Yh.
Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named(k f:funname):=bool_decide(f=k).
End QcGh.
Module QcGi.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QaNP Qcf QkY Qgw QT Qag Qc7 Qav Qap QcGg Qbp Qaj QaM QoJ Qd9 QaX QQ Qno QFu Qai QoK QcGh Qaf QfZ Qao QJ Qac Qah Qri Qaa QcP Qb4 QN QG QjG Qam Qay QbX Qau Ql4 Qq3 QAY.
Open Scope N_scope.
Local Abbreviation child_body:= (Yi guestFn_start_child).
Local Definition child_start_edges:=
[declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.
Local Example child_start_route_checked:unique_route child_start_edges Yhqs child_body Qgw.YXe/\
spine_check child_start_edges Yhqs Y1r child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition Yhqv:=before_mark Y1r YmI.
Local Definition Yhqw(f:funname):=bool_decide(f=strlit "state_snapshot").
Local Definition Yhqx:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].
Local Example child_prep_keeps_order_keys:List.forallb(fun k=>List.forallb(entry_ok k Yhqw)(functions guestAst) &&keeps_key k Yhqw Yhqv)Yhqx=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Local Lemma Yhqy {F}(en caller:state 64 F):code en=Yh ->YcEB caller YmI en ->forall key,List.In key Yhqx ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(YfJ _ _ _ _ _ Path)as(finish&Run&Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table&Kept).
rewrite<-(f_equal snd Same:globals finish=globals caller).
exact(Yar key Yhqw Table(Yhqv,en)Code Kept _ _ Run).
Qed.
Local Lemma Yhqz {F}(start caller:state 64 F):code start=Yh ->reached QG.entry_call start Qgw.YXe caller ->Ybpe(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route&Stops).
destruct(YeG _ _ _ _ _ _ Route Code At)as(en&Origin&Follow).
pose proof(YP _ _ Code _ _ Origin)as Ce.
pose proof(YtK _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(YcEB caller(Dec(strlit "csnap")One(Const(n2w 0))
(Seq Ygi YcQr))en)in Path.
pose proof(Y0R Y1r Yap0 caller en(strlit "csnap")One(Const(n2w 0))
(Seq Ygi YcQr)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(Yb4F Y1r Yap0 caller _ Ygi YcQr
eq_refl Enter)as(checked&Prefix&Rest).
destruct(Yb4F Y1r Yap0 caller checked YcQp _
eq_refl Rest)as(guarded&Guard&Tail).
pose proof(YcED caller guarded _ Tail)as Before.
destruct(Yb4F Y1r Yap0 caller guarded YcQq YmI
eq_refl Before)as(setup&Open&After).
assert(Cguard:code guarded=Yh).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(YbE _ _ guarded setup None Open Logic.I)as(vs&body&ls&rt&value&out&Args&Lookup&Run&_& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cguard Yadf Lookup)as ->.
pose proof(Ybpf(set_locals ls(dec_clock guarded))out value Cguard Run)as(_&rec&Current&Order).
set(z:=set_locals(locals guarded)out)in*.
assert(Cz:code z=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(Yhqy z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp&sp&Fp&Sp&Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+rewrite K;[exact Sp|right;right;left;reflexivity].
+exact Le.
Qed.
Local Transparent Yh.
End QcGi.
Module QcGj.
Import Q0k Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAS QbAX QjA Qj8 QdG QG Qaf QJ SiteTracker QHG QaT QkT Qag Qaa Qnq QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Import QbAd Qyk QbAs QafQ Qbe QfI Qah Ql3 Qaw Qac Qay QaB Qmf Qat QaE Qb5A QaF QjA QbAt Qax Qmd QcG Qco QbL Qfl Qan6 QfE QaS QbAO QbAu.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yh.
Lemma Yhr0 {F}(en t:state 64 F)rv:mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x/\
QJ.entry_call x(strlit "log_append")log_args body ls rt/\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)as(vs&b&ls&sh&w&z&last&Args&Look&_&Reader&At&Tail& ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@Ytn F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YLp _ _ _ _ _ Tail)as[Zero|(u&Gate&Rest)].
- left;unfold test in Zero;cbn[Yi guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as<- <- ||discriminate Zero.
exact(f_equal(fun o=>fst o)Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YfFh _ _ _ tail_checked _ en u last rv Ru Rest)as(x&fin&Rx&Split&Back).
destruct(YaD log_site _ _ _ _ eq_refl Split)as(done_&Call&End);apply Ypj in End;subst fin.
destruct(YaL YI log_site x)as(cost&Work).
destruct(YCf _ _ _ _ _ Call Work)as(lvs&lb&ll&lr&v&z' &_&A&L&B&_& -> &_).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.
Import QZ QY QU Qae Qad Qcc.
Local Example heap_checks:forallb(YaG YfFl writer_family)(functions guestAst)=true/\
YjY[]emitter=true/\Yhm emitter=true/\excludes_site Yl1 Ymb emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")Ymw emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yh(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yi guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yhr1 input ctxt s0 k en t parent cursor hp rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH parent ->YF en parent ->Yo en hp ->w2n hp<=w2n Yz ->YgX en parent cursor ->scratchStart<=w2n cursor ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Y0u t parent(w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Yhr0 en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- exact(Yf95 en t parent _ Same(YfDu en parent cursor Lower Fresh)).
- pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(YfFi input ctxt s0 k en x log_site log_args parent cursor D(proj1 M)Enter Fr Fresh Lower At(conj eq_refl eq_refl))as(l&data&Lo&Bounds&End&Field&Data&Count&Cap).
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Ynf emitter en(w2n hp)(proj1 Me)NoReset YfFl Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
destruct(Ydl x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydl x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
destruct(YfDw(set_locals ls(dec_clock x))z parent l data 0 4 h entry v(path_mapped _ _ _ _ Me At)Fr Ptr(proj2 Bound)Field(conj Data(conj Count Cap))ltac:(lia)ltac:(lia)Bounds End Name Log Ex)as(_&Scratch).
apply(Yf95 z t parent _ Same);exact(Yf94 z parent(w2n data) (w2n cursor+1)ltac:(lia)Scratch).
Qed.
End QcGj.
Module QcGk.
Import Qag QcR Qak Qac Qam Qb4 Qad Qap QaB.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaV QAl QbG Qav Qb3n Q1W Qic QcN QT QG QQ QJ Qaf Qab Qae QgF Qaq Qar QaA QbF.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3R Qb3Q Qcy Qai QdX Qan QaR Qgs Qcz Qgc Qgn Qaa Qao Qbn QU Qad Qb1.
Import panProps.
Import Qb3P Qaj QiI.
Import finite_map.
Import string.
Import mlstring.
Import QDp QcGD QdB Qtn QcH Qbo.
Import panLang.
Import QgI QTE QdN Q9l QOv Qah QaH Qbu.
Local Abbreviation getter:=(Yi guestFn_get_account).
Import QcGE Q1W QcGF QcGc QZJ QcGL Q1Y QCI QbLq Qdz QaD Qaz QY Qb8R QgJ QN.
Local Abbreviation move:=(Yi guestFn_move_ether).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import Qbs Q4w Qbg Qvd QcGd QcGf QcGe QZi QbAt QjA Qj8 QbFE QbFB QzQ Qfb QaG QaU QiL QT0 Qap QdG Qq5 QaK QZ QbD Qae Qbl Q5R QdT QaF QbAX Q2P QYG QcGT QcGg QcGi Qc7 QjW Qno QjG.
Import Parameters.
Import QbAd QcGj.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Local Abbreviation startup:=(Yi guestFn_frame_start).
Local Opaque Yh evaluate guestAst.
Local Example emitter_decl:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:YeH(strlit "move_ether")=true/\YeH(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QM4 QK9 Q1j.
Theorem Yhr2 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(exists dst,Yj s msg 32=Word dst/\Yb6 20 owns dst) ->YF s child ->YH child ->Yj s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->YbO bs tx log bo arr floor ->
(forall en,reached startup s move en ->Ybt en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\YgX s child(rec+n2w 103)%w) ->commit_rows s tx fence ->YL0 s bs tx msg fence first ->Yfbm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun w=>watch w \/w2n child<=w2n w)s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered(dst&Target&QD)Active Fr Link Away Geo Journal(rec&Cur&Low&Gap&FreshS)RowsStart(from&extra&FromS&FromQuery&GroupS)p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:YF p child)by(change(YF(Yl p)child);now rewrite Frame).
assert(LinkP:Yj p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycg p child 112 Mp Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p(Seq YuR Ykq)(YC2 p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YW1 p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p YuR(YC2 p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:Y7 p bs tx msg fence first extra)by exact(YuU s p bs tx msg fence first extra Frame GroupS).
pose proof(YqH p bs tx msg fence first owns extra(proj1 RegP)Extra)as Group.
assert(QF:Yb6 20 wide from).
{ destruct FromQuery as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:Yj p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>Yj z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->Yd8(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal(@globals _ _)Frame:globals p=globals s).
destruct(Yhqt start s(proj1 M)Root)as(caller&Same&Path).
assert(Ordered:Ybpe(globals s)).
{ change(Ybpe(globals(Yl s)));rewrite Same;destruct Path as[R|Ch].
- exact(Ye0O start caller(proj1 M)R).
- exact(QcGi.Yhqz start caller(proj1 M)Ch). }
destruct Ordered as(ptr&Name&fp&sp&Fp&Sp&RangeO);rewrite Cur in Name;injection Name as<-.
rewrite Yq in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,YN site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->lower<=clock z ->Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(YbN _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(Yn _ _ _ _ _ _ To At)as Nested.
pose proof(YP _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(Yl p)tx fence);now rewrite Frame).
assert(Dst:Yj p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>Yj z msg 32)Frame)Target)).
destruct(Yhqp p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> &Sender&Recipient).
destruct(YcD x z _ _ _ _ _ r Cx(proj1 transfer_quiet)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o&ls0&rt0&V&E&Ex&Cl&N&Hp&Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(YdcZ p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(YgM p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp(conj Group(proj2 RegP))
(or_introl(Sub _ _(or_intror(conj eq_refl eq_refl))))Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold Ybq;right;right;right;right;right;auto).
pose proof(YOz p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr&Cat);split;[exact(YdY st bs tx msg fence first wide owns(fun b len O=>or_introl O)Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:Ybs z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
(commit_rows z tx fence/\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)by(destruct B as(Rz& (_&Hi) &Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(Yhqr input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O(Yn _ _ _ _ _ _ Root Nested)Room Range(fun b len B=>or_introl(Sub b len B))_ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia)_ RowsEn Full Run Cut).
+intros a W;destruct(Covered a W)as(b&len&R&Fit);exists b,len;exact(conj(or_introl R)Fit).
+destruct QD as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_introl R)Cell)].
+intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(YhqQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp(Yn _ _ _ _ _ _ At Read)(Order a Later)ltac:(unfold high in Later;lia)Body Time Room(fun b len B=>or_introl(Sub b len B))Addr Operand Ru). }
pose proof(Yn _ _ _ _ _ _ Pre Visit)as Caller;pose proof(YbN _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(Yn _ _ _ _ _ _ To At)as Nested.
pose proof(YP _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(Ygb x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold Yfbd in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz&Above&W);split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|apply Above;rewrite Yq by(pose proof(w2n_lt child);lia);lia]].
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yq by(pose proof(w2n_lt child);lia);lia).
unfold YF in Ap,A;rewrite Ap in A;injection A as<-.
apply(YfDu z child(rec+n2w 103)%w Low).
apply(YtJ p z child(rec+n2w 103)%w Fr).
*change(YgX(Yl p)child(rec+n2w 103)%w);now rewrite Frame.
*intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(YdcZ p x site args(proj1 Mp)Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(YcD x z _ _ _ _ _ r Cx(proj2 transfer_quiet)Enter Run Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:YgX p child floorA)by(change(YgX(Yl p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->YN q(strlit "emit_transfer_log")actual ->YgX u child floorA).
{ intros q u actual Path H;apply(YtJ p u child floorA Fr Fresh);intros w Later.
refine(YW7 input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(YfFk input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr(AtEmitter site x args Caller Here)Low Re(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))Run)as(Rz&W).
split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|]].
exact(YfTL input ctxt s0 k p site x args _ ls rt child floorA w D(proj1 M)Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yq by(pose proof(w2n_lt child);lia);lia).
unfold YF in Ap,A;rewrite Ap in A;injection A as<-.
destruct(proj1 Re)as(h&os&fs&warm&Ptr&_&Max&_).
refine(Yhr1 input ctxt s0 k en z child floorA h value D M(Yn _ _ _ _ _ _ Rp At)Fr _ Ptr Max(AtEmitter site x args Caller Here)Low Run).
exact(eq_trans(proj2(Yal _ _(proj1 QkT.closed_active_frame)_ _ _ _(proj1 Mp)
(proj1 QkT.prologue_keeps_active)At))Ap).
Qed.
End QcGk.
Module QcGl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbh QaR QeJ QfG Qb37 Qas Qaq Qbo Qae QbA Qa9 QtL Qdh Qep QdW Qjs QRu Ql7 Qab QZ QQ QG QU QaI Qbq QaH Qad Qa3 Qn0 QkS QbP QY Qb9 QaA QcK Qbs QaW Qdc Qbd QaQ QbQ QaP Qm0 Qd8.
Open Scope N_scope.
Theorem Yhr3 {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:offset<=168 ->offset<>152 ->offset<>160 ->Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h&old&fresh&ws0&Ptr&A&Max&Bl&Tr&Fence&Msg&Top&Bs&Ts&Block&Tx&Warm&Gr&ND&Fits).
unfold Yo in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YV b k msg 176 ->YB b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,YZ r b n ->YB b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Avoid).
destruct(Ycw s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YV;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaR t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaR s msg row item ->YaR t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:Yc1 t top owns((old++fresh)++ws0)).
{ apply(YkI s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
Qed.
End QcGl.
Module QcGm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi7 QdL QaF QadM Qam Qak QaL QaG QaP QaB Qay Qrn QJ Qaf Qfw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import QadO QacD Qc0 Qad Qae Qab QK5 Qa2 Qd2.
Import QavS QavU QoD QBZ Qdj Qabv QadP QadN ProtectedGlobal Qag QcGl QcN QiG Qai QG Qaa Qac Qbo.
Lemma Yhr4 {F}(s t:state 64 F)child msg bank err rv a:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->w2n a<scratchStart ->(a=(msg+n2w 48)%w ->memory s a=Word bank) ->evaluate(YxH,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Same Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfs(strlit "ev")200)(Const(n2w 0)))(Seq YdE7(Seq YdE8 YdEB))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybl _ _ _ _ First)as(Lu&Gu),(Ybl _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbK _ _ _ _ _ _(Ybe s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&Written&Wu).
destruct(YbK _ _ _ _ _ _(YdC u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YQ _ _ _ _ First M)as Mu;pose proof(YQ _ _ _ _ Second Mu)as My.
destruct(YeGs y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeGt z last child err a(YQ _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(YbkF YdEB last a(proj1(YQ _ _ _ _ Halt(YQ _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdEB eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy by(apply(heap_away_child child a Fr Low);lia).
destruct(classic(a=(msg+n2w 48)%w))as[->|Diff];[rewrite Written;now rewrite Same|apply Wu;exact Diff].
Qed.
Theorem Yhr5 {F}(start h t:state 64 F)lower child msg bank rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->Ya h(strlit "prep_reservoir")bank ->Yj h msg 48=Word bank ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k Yyc ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
forall a,w2n a<scratchStart ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run.
split;[exact(proj1(YeGx start h t lower child msg rv Yyc registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run))|].
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdE5 h t _ Run)as(err&Err).
destruct(YdE4 h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in End.
destruct(YaD journal_call YxH h t _ eq_refl End)as(u&Call&Rest).
destruct(YdEE h u(proj1 Mh)Snap Call)as(Frame&Names).
pose proof(f_equal(@memory _ _)Frame:memory u=memory h)as Mem.
intros a Low;rewrite<-Mem;apply(Yhr4 u t child msg bank err rv a(YQ _ _ _ _ Call Mh)Fr).
- change(YF(Yl u)child);now rewrite Frame.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- unfold Ya;now rewrite Names.
- exact Low.
- intros ->;now rewrite Mem.
- exact Rest.
Qed.
Import QaR QaA QbP.
Theorem Yhr6 {F}(start h t:state 64 F)lower child msg bank rv bs pl rows n bo arr tx log buf ws dir floor fence first owns packet bytes:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->Ya h(strlit "prep_reservoir")bank ->Yj h msg 48=Word bank ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->owns packet bytes ->w2n msg+176<=w2n packet ->Ybs h bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Ybs t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\
forall a,w2n a+8<=w2n packet ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run O Room Reg.
destruct(Yhr5 start h t lower child msg bank rv M B U P At Time Fr Ev Msg Snap Bank Cell Run)as(Keys&Words).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits _ _ O)as Bound.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Heap:table_heap_frame h t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
split;[apply(YgM h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M At)Reg O Room Heap);apply Keys;cbn;tauto|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End QcGm.
Module QcGn.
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
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qfb QaU Qbn Qda.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qgg Qyd Q0O QMS Qeb QbC QbE QaNd Q5O Qaa QU Qam Qag ProtectedGlobal Qa2 Qbc.
Import Qbj Qkr QbB QC0 Qbr QcY QzP Qga QMr Qaad QAH Qxj QaA8 Qax QVq QaO Qbw QZ QaL QY QjM QFj QaF Qb3H QaH Qac QHI Qjz.
Local Example create_arm_exits:never_normal create_arm=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhr7 {F} raised root(start en t:state 64 F)child msg ret:reached root start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yan en child 112 msg ->Yj en msg 24=Word(n2w 0) ->evaluate(YaI,en)=(Ydy raised ret,t) ->exists s last,reached root start create_arm s/\Ya s(strlit "msg")msg/\
Yl s=Yl en/\Yl t=Yl last/\
evaluate(create_arm,s)=(Ydy raised ret,last).
Proof.
intros At Ev(Dom&Link)Zero Run.
rewrite dispatch_reads_message in At,Run.
destruct(Yd83 raised _ _ _ _ _ _ _ Run)as(v&last&Read&Tail&Exit).
rewrite(YeI en child 112 msg Ev Dom Link)in Read;injection Read as<-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(R:reached root start YbR8 s).
{ eapply reached_child;[exact At|apply dec_run;[exact(YeI en child 112 msg Ev Dom Link)|reflexivity]]. }
rewrite recipient_prefix in Tail,R.
assert(One:forall w,eval s YLm=Some(ValWord w) ->w=n2w 1).
{ intros w G;change(eval s(Cmp Equal YZT(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZT)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIK s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yj en msg 24=Word v)in T;rewrite Zero in T;injection T as<-.
change(Some(ValWord(n2w 1))=Some(ValWord w))in G;now injection G. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s YLm)as[[[w]| |]|]eqn:G;try(destruct raised;discriminate Tail).
specialize(One w eq_refl);subst w.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
exists s,last;split.
- eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
exact(branch_run YLm create_arm panLang.Skip s(n2w 1)G).
- split;[exact M|split;[reflexivity|split;[subst t;reflexivity|]]].
destruct(evaluate(create_arm,s))as[[res|]z]eqn:E.
+now inversion Tail.
+exact(False_rect _(Ydza _ create_arm_exits _ _ E)).
Qed.
Import Qnm QbI.
Import extra.
Definition Y0U:=match create_arm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Example read_binding:create_arm=DecCall(strlit "pre")One(strlit "get_pre_state_account")[Yd47]Y0U.
Proof. reflexivity. Qed.
Local Example pre_lookup:FLOOKUP Yh(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(Yi guestFn_get_pre_state_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque create_arm Y0U Yi.
Theorem Yhr8 {F} raised root(start s t:state 64 F)msg key ret:reached root start create_arm s ->code s=Yh ->Ya s(strlit "msg")msg ->Yj s msg 32=Word key ->evaluate(create_arm,s)=(Ydy raised ret,t) ->exists en fin v post last,reached root start(Yi guestFn_get_pre_state_account)en/\
Ya en(strlit "addr")key/\Yl en=Yl s/\
evaluate(Yi guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) /\
reached root start Y0U post/\Yl post=Yl fin/\
evaluate(Y0U,post)=(Ydy raised ret,last) /\Yl t=Yl last.
Proof.
rewrite read_binding;intros At C M K Run.
destruct(Yd82 raised _ _ _ _ _ _ _ _ _ _ C(YhT(strlit "get_pre_state_account")eq_refl)At Run)as(vs&b&ls&rt&v&fin&last&Args&Lookup&In&Read&Post&Tail&Exit).
rewrite C in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ pre_lookup Lookup)as(w& -> &Addr& ->).
change(match eval s Yd47 with Some a=>Some[a]|None=>None end=Some[ValWord w])in Args.
destruct(eval s Yd47)as[a|]eqn:E;[injection Args as ->|discriminate].
destruct(YIK s _ 32 w E)as(m&L&Cell).
unfold Ya in M,L;rewrite M in L;injection L as<-;rewrite K in Cell;injection Cell as<-.
do 5 eexists;split;[exact In|split;[exact Addr|split;[reflexivity|split;[exact Read|split;[exact Post|split;[reflexivity|split;[exact Tail|exact Exit]]]]]]].
Qed.
End QcGn.
