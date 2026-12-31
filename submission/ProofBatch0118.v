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
Module QcFc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr QN QJ QY QaT Qau Qat Qab QaP.
Import panLang.
Import QT.
Import QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG.
Import extra.
Import SiteTracker QbJ.
Import Qa4 Qag QeB Qa8 Qc0 Qol Qp8 Qw9 QHG Qlf QaE QiG.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Lemma YhkV {F}(en site:state 64 F)bo arr pl rows n bs cells c log:code en=Yi ->Ylp bo arr pl rows n bs cells en ->cells c ->reached Yag en YcO site ->FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr.
Proof.
intros C(_&All)Cc R Js.
destruct(All c Cc)as(_& (idx&hp&key&j&owner&tab&_&_&Log&_&_&_&End&Gap&_) &_).
rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ C(eq_refl:keeps_key(strlit "journal")Ydu Yag=true)R))in Js.
rewrite Log in Js;injection Js as<-.
exact(conj End Gap).
Qed.
  Lemma YhkW {F}(en mid site:state 64 F)bo arr pl rows n bs cells c log:code en=Yi ->Ylp bo arr pl rows n bs cells en ->cells c ->evaluate(Qc0.fresh_tx_call,en)=(None,mid) ->caller_path YnH YcO site(Ydm false)mid ->FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128.
Proof.
intros C Inv Cc Fresh Path Js.
assert(LocalSite:reached Yag en YcO site)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ Path)]).
destruct(YhkV en site bo arr pl rows n bs cells c log C Inv Cc LocalSite Js)as(E&G);lia.
Qed.
End QcFc.
Module QcFd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW Qan Qai QG QN QJ QY QaT Qau Qar Qay Qat Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaN ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q69.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ Qb7.
Import Qb31.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Theorem YhkX input ctxt s0 k out s t lower key rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "sender")key ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,regions b len ->w2n bs<=w2n b) -> (w2n bs<=w2n(YD bs) ->regions(YD bs)64) ->query_owned regions key ->YcH bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->YcH bs pl rows n bo arr tx log buf regions t/\withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,regions b len ->YA b len a ->w2n bs<=w2n a ->w2n(YD bs)+52<=w2n a ->memory t a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender SB Fl Low Buf Key Tx High Own Q L C.
destruct(Yekp input ctxt s0 k s t lower key rv D U P(reached_trans _ _ _ _ _ _ Out Site)Run Cut Sender)as(next&last&Visit&Rest&Exit&Name&Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf cell dir floor regions SB Fl Low Buf ltac:(lia)High Q L C)as(Ln&Cn&First).
destruct(ordinary_admission_suffix_words input ctxt s0 k out next last rv bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Site Visit)Fl Low Buf Key Tx Own Rest Ln Cn)as(Lt&Ct&Words).
split;[change(YcH bs pl rows n bo arr tx log buf regions(Yl t));rewrite Exit;exact Lt|split].
- exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Ct).
- intros b len a I A Lo Hi;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Words b len a I A Lo Hi)(First b len a I A)).
Qed.
End QcFd.
Module QcFe.
Import QbJd.
Import alignment.
Import Qxh QaX.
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
Import QU QaN Qak Qdc QJ.
Local Opaque evaluate Yi.
Import QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 QaM QaH Qgv QfC QtE QbJ Qmr Qxh QbJd Qab QaNR.
Local Opaque evaluate Yi guestAst Yh.
Local Definition YhkY:prog 64:=Store(increment(strlit "tx")(n2w 0))(loc "t").
Local Definition YhkZ:prog 64:=If(Cmp asm.NotEqual(RField 0(loc "top"))(Const(n2w 1)))(Raise(strlit "TxErr")(Const(n2w 3)))Skip.
Theorem Yhka {F}(s b:state 64 F)tx tag:code s=Yi ->caller_path(Yfu "lst")YbD0 b YQ3 s ->Ya b(strlit "tx")tx ->Ya b(strlit "t")tag ->Yj b tx 0=Word tag.
Proof.
intros C Path Tx Tag;pose proof(Y60 _ _ _ _ _ Path)as P.
change(follows_route[seq_second;seq_second;seq_second;declaration_tail;declaration_tail;declaration_tail;seq_second;seq_second;seq_second]YQ3 s YbD0 b)in P.
do 7(let q:=fresh "q" in let u:=fresh "u" in destruct P as(q&u& [= <-] &_&P)).
change(follows_route[seq_second;seq_second](Seq YhkY(Seq YhkZ YbD0))u5 YbD0 b)in P.
destruct P as(q&after_store& [= <-] &StoreEdge&q' &v& [= <-] &GuardEdge&_& ->).
inversion StoreEdge;subst;inversion GuardEdge;subst.
match goal with A:evaluate(YhkY,?before)=(None,?post),B:evaluate(YhkZ,?post)=(None,b) |- _=>rename A into Put;rename B into Check end.
pose proof(YcQo _ _ _ _ _ Check)as B.
subst b.
destruct(Ybl _ _ _ _ Put)as(Loc&G).
unfold Ya in Tx,Tag;rewrite Loc in Tx,Tag.
destruct(YbS _ after_store _(loc "t")_ tag(Ybh _ _ tx(n2w 0)Tx)Tag Put)as(_&Cell&_).
exact Cell.
Qed.
End QcFe.
Module QcFf.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import Qaa QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ QnP Q9j Qbp Qmr QhC Qcz Qf1.
Import alignment.
Import QaXY QbJY QaX QbJb QbJe Qcz.
Local Abbreviation choice:=(Seq Y9v(Seq YfjN YfjO)).
Local Opaque evaluate Yi guestAst.
Local Example choice_scoped:prefix_target Y4c[strlit "t";strlit "tx"]YKq=Some choice.
Proof. reflexivity. Qed.
Local Lemma Yhkb {F}:@Yfjd 8 F(before_mark Y4c YKq).
Proof.
cbv[YKq YbD0 YQ3 YbCy YbCz prefix_target Yfu Y4c YzL Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply ProofBatch0087.QbJb.prefix_read;reflexivity|apply ProofBatch0087.QbJb.prefix_store;split;vm_compute;discriminate||reflexivity|apply ProofBatch0087.QbJb.prefix_seq;[reflexivity| |]|apply ProofBatch0087.QbJb.prefix_if|apply ProofBatch0087.QbJb.prefix_decl;[discriminate|]|apply ProofBatch0087.QbJb.prefix_framed_call;[lia|first[exact(@Ycpf F)|exact(@Ycpe F)|exact(@YbBO F)|exact(@Ycpg F)]]|apply ProofBatch0087.QbJb.prefix_bind;[lia|discriminate|exact(@Ycph F)|]].
Qed.
Theorem Yhkc {F}(en b:state 64 F)tx hp fp sp:mapped en ->Ya en(strlit "tx")tx ->aligned 3 tx ->YaH en hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->caller_path Y4c choice b YKq en ->Yj b tx 0=Yj en tx 0/\FLOOKUP(locals b)(strlit "t")=FLOOKUP(locals en)(strlit "t").
Proof.
intros M T A P O Fit Route;split.
- destruct(YfM _ _ _ _ _ Route)as(z&E&Data).
destruct(Yhkb en z tx hp fp sp M P O T A Fit E)as(_&Words).
unfold Yj;rewrite<-(f_equal fst Data:memory z=memory b),Words;[reflexivity|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- exact(Yfk5 _ _ _ _ _ _ Route choice_scoped _(or_introl eq_refl)).
Qed.
End QcFf.
Module QcFg.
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
Import Qa6 Qbc QaN.
Import panProps.
Import Ast.
Import Qa0a QYB QxW QQ QbJN QYJ Qdc QbJY.
Local Opaque evaluate Yi guestAst YfjO.
Lemma Yhkd {F}(s t:state 64 F)tx arr j count lo hi(tab:word 64):mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "arr")arr ->Ya s(strlit "k")(n2w j) ->Ya s(strlit "t")(n2w 4) ->Ysv s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(Y9v,s)=(None,t) ->Ya t(strlit "tx")tx/\exists key,Ya t(strlit "w")key/\lo<=w2n key/\w2n key+27<=w2n tab.
Proof.
intros M Tx A K Tag Rows J End Run.
assert(Guard:eval s recipient_guard=Some(ValWord(n2w 1))).
{ change(eval s(Cmp NotLower(loc "t")(panLang.Const(n2w 3)))=Some(ValWord(n2w 1)));cbn[eval loc];rewrite Tag;reflexivity. }
unfold Y9v in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
change(evaluate(YfjM true,s)=(None,t))in Run.
destruct(YbEc _ _ _ _ Run)as(vs&pc&ls&sh&val&z&Args&L&Body& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as<-.
split;[apply Yat;[discriminate|exact Tx]|].
unfold lookup_code in L;rewrite(proj1 M),Yad0 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YfjA en z arr count lo hi j tab val M ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Rows J End Body)as(key& -> &Range).
exists key;exact(conj(YaT _ _ _)Range).
Qed.
End QcFg.
Module QcFh.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QZ QaH QaO QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qaa Qa6 QaM QaN.
Import panProps.
Import Ast.
Import Qa0a QxW QQ QYJ Qdc QaD QbJY QbJb QaXY QnP Qd1 QaP.
Import alignment.
Local Opaque evaluate Yi guestAst YfjO.
Import QcFg Qdx.
Local Example returns_tx:YbQD(strlit "tx")YfjO=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhke {F}(s t:state 64 F):evaluate(Y9v,s)=(None,t) ->exists tag,Ya s(strlit "t")tag.
Proof.
unfold Y9v;rewrite evaluate_eqn;cbn[evaluate_body].
change(recipient_guard)with(Cmp NotLower(loc "t")(panLang.Const(n2w 3))).
cbn[eval loc];destruct(FLOOKUP(locals s)(strlit "t"))as[[[w]| |]|]eqn:E;try discriminate.
intros _;exists w;exact E.
Qed.
Theorem Yhkf {F}(b fin:state 64 F)ret tx arr j count lo hi(tab hp fp sp:word 64):mapped b ->evaluate(Seq Y9v(Seq YfjN YfjO),b)=(Some(panSem.Return ret),fin) ->Ya b(strlit "tx")tx ->Ya b(strlit "arr")arr ->Ya b(strlit "k")(n2w j) ->Ysv b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->YaH b hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp -> (exists tag,Ya b(strlit "t")tag) /\Yj fin tx 0=Yj b tx 0/\ (Ya b(strlit "t")(n2w 4) ->exists key,ret=ValWord tx/\Yj fin tx 152=panSem.Word key/\lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(YaE Y9v _ b fin ret eq_refl Exec)as(c&Read&Rest).
destruct(YaE YfjN _ c fin ret eq_refl Rest)as(after&Put&Tail).
assert(Choice:@Yfjd 8 F Y9v).
{ unfold Y9v;apply ProofBatch0087.QbJb.prefix_if;unfold YfjM,YOT;apply ProofBatch0087.QbJb.prefix_framed_call;try lia;[apply YbBO|apply Ycpg]. }
destruct(Choice b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc&Prev).
assert(T:Ya c(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")Y9v eq_refl _ _ _ Read Logic.I);exact Tx).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact T).
assert(Pa:YaH after hp fp sp)by(unfold YaH;rewrite(proj2(Ybl _ _ _ _ Put));exact Pc).
pose proof(Yfjf after fin tx hp fp sp ret(YI _ _ _ _ Put(YI _ _ _ _ Read Mb))Ta Al Pa O Fit Tail)as Keep.
assert(F152:w2n(tx+n2w 152)%w=w2n tx+152)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(F0:w2n(tx+n2w 0)%w=w2n tx)by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
split;[exact(Yhke _ _ Read)|split].
- unfold Yj;rewrite Keep by lia.
rewrite(YsW c after _ _(tx+n2w 152)%w(w2n tx+8)(YI _ _ _ _ Read Mb)(Ybh c _ tx(n2w 152)T)ltac:(lia)Put)by lia.
apply Prev;lia.
- intros Tag;destruct(Yhkd b c tx arr j count lo hi tab Mb Tx A K Tag Rows J End Read)as(_&key&W&Bounds).
destruct(YbS c after _(loc "w")_ key(Ybh c _ tx(n2w 152)T)W Put)as(_&Cell&_).
exists key;split;[eapply(YbQE _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold Yj;rewrite Keep by lia;exact Cell.
Qed.
End QcFh.
Module QcFi.
Import Qae QbJe QaWP QbJa QbJd Qbc Qdt.
Import alignment.
Import Qxh QbE QaX.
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
Import QU QaN Qak Qa4 QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ Qfv Qbq Qba QZ.
Import Parameters SourceSemantics.
Import Qad Qax QhF Qa2 ProtectedGlobal Qbq.
Import Q6F Q7U QWH Qa6 Qgv QhP QfC Qas Q52 QtE QbJ Q9j QAo Qbp Qmr QbJY QbJc QxW.
Local Example read_path:prefix_target Y4c[strlit "tx";strlit "lst"]YKq=Some(Seq Y9v(Seq YfjN YfjO)).
Proof. reflexivity. Qed.
Local Example read_checks:arena_check decoder_arenas(before_mark Y4c YKq)=true/\ call_global_check heap_key(enabled YbCx)(before_mark Y4c YKq)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Definition after_arr:=match YKq with Dec _ _ _ q=>q|_=>Skip end.
Local Definition at_recipient:=Seq Y9v(Seq YfjN YfjO).
Local Example arr_path:unique_route(spine_route Y4c after_arr)Y4c after_arr at_recipient.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma slice_binding_array {F}(s t:state 64 F)arr count:code s=Yi ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->caller_path Y4c at_recipient t YKq s ->Ya t(strlit "arr")arr.
Proof.
intros C L P;pose proof(Y60 _ _ _ _ _ P)as Path.
change(follows_route(declaration_tail::spine_route Y4c after_arr)YKq s at_recipient t)in Path.
destruct Path as(q&u& [= <-] &Edge&Tail).
assert(A:Ya u(strlit "arr")arr).
{ inversion Edge;subst;match goal with H:eval s _=Some _|-_=>cbn[eval]in H;rewrite L in H;injection H as<- end;apply YaT. }
unfold Ya;rewrite(YmY _ _ _ _(strlit "arr")u t arr_path eq_refl(YfB _ _ _ _ C Edge)Tail);exact A.
Qed.
Lemma slice_binding_count {F}(s t:state 64 F)arr count fields:FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) ->Ya s(strlit "nfields")fields ->caller_path Y4c at_recipient t YKq s ->count=fields.
Proof.
intros L N P;pose proof(Y60 _ _ _ _ _ P)as Path.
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
Local Lemma materialized_slices {F}(en mid:state 64 F)args params sh h f sp p rem out:mapped en ->YaH en h f sp ->YbA h f sp ->w2n p+w2n rem<=w2n h ->args=[ValWord p;ValWord rem] ->lookup_code Yi YbAx args=Some(Yh guestFn_rlp_list_to_slices,(params,sh)) ->evaluate(Yh guestFn_rlp_list_to_slices,set_locals params(dec_clock en))=(Some(panSem.Return out),mid) ->exists count,out=panSem.RStruct[ValWord h;ValWord count] /\Ysv mid h(w2n count)(w2n p)(w2n p+w2n rem).
Proof.
intros M P O Bound ->Look Run.
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
destruct(materialized_args(dec_clock en)_ _ _ _ _ p rem Fn Look)as(Par&Length).
exact(Ycls(set_locals params(dec_clock en))mid h f sp p rem out M P O Par Length Bound Run).
Qed.
Local Example tx_outer_slots:prefix_target(Yfu "tx")[strlit "p";strlit "len"]YzL=Some YbCz.
Proof. reflexivity. Qed.
Local Example tx_before_heap:call_global_check heap_key(enabled YbCx)(before_mark(Yfu "tx")YzL)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcFe QcFf QcFh.
Theorem Yhkg {F}(s t:state 64 F)ret:mapped s ->Y7 s ->evaluate(YzL,s)=(Some(panSem.Return ret),t) ->exists b pre tx arr count j,reached YzL s YbD0 b/\reached YzL s Y9v pre/\Ya pre(strlit "tx")tx/\ FLOOKUP(locals pre)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord count]) /\ Ya pre(strlit "arr")arr/\Ya pre(strlit "k")(n2w j) /\3<=j<=5/\j<w2n count/\(forall p len base,Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->0<w2n len ->w2n p+w2n len<dimword 64 ->base=tx/\w2n tx+400<=w2n arr/\Yfk0 b(w2n p)(w2n p+w2n len)) /\(forall p rem,eval b(RField 1(Var Local(strlit "top")))=Some(ValWord p) ->eval b(RField 2(Var Local(strlit "top")))=Some(ValWord rem) ->w2n p+w2n rem<=w2n arr ->Ysv pre arr(w2n count)(w2n p)(w2n p+w2n rem)) /\forall lo hi(tab:word 64),Ysv pre arr(w2n count)lo hi ->hi+7<=w2n tab ->exists key,ret=ValWord tx/\Yj t tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab) /\ (Yj t tx 0=Word(n2w 4) ->lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M Arenas E;destruct decoder_prefix_checks as(First&Second&_&Heap2&_);destruct read_checks as(Third&Heap3).
destruct(Yg9 _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&_&Bind1).
destruct(Ysm _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path1 First M Arenas)as(tx&fp&sp&P&O).
assert(Ma:mapped a)by(split;[rewrite(Ymf _ _ _ _ R1);apply M|rewrite(YbJ _ _ _ _ R1);apply M]).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAp _ _ _ _(dec_clock a)allocated tx fp sp v(proj1 Ma)P O L Alloc)as(-> &Room&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")tx)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yg9 _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Mb:mapped b)by(split;[rewrite(Ymf _ _ _ _ Rb);apply M|rewrite(YbJ _ _ _ _ Rb);apply M]).
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD1 _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yac tx(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbBD(set_locals params(dec_clock b))mid h f sp' out Mb Pb Ob Slices)as(n& -> &_&SliceRoom&P2&O2& (_&_&BelowSlice) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _(set_locals params(dec_clock b))_ _ Slices Mb).
destruct(Yg9 _ _ _ _ read_path _ _ _ _ _ R3 Body)as(pre&last&Path3&R&Slots3&End).
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path3 Third M2(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P2 O2)))))as(hp&ff&ss&P3&O3).
pose proof(YbD1 _ _ _ _ _ Path3(proj1 M2)Heap3)as H2.
assert(Hp:hp=Yac h(n2w(w2n n*16)))by(pose proof(proj1 P3)as H;change(FLOOKUP(globals pre)heap_key=Some(ValWord hp))in H;rewrite H2 in H;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite(proj1 P2)in H;injection H;auto).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
assert(Mp:mapped pre)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(Before:w2n tx+400<=w2n hp)by(change(w2n(n2w 400:word 64))with 400 in Room;subst h hp;lia).
destruct(Ysm _ _ _ _ _ Path2 _ _ Bind2)as(e2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Ysm _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
  destruct(Ybd _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
lazymatch type of Look with lookup_code _ _ ?args=_=>assert(Eq:args'=args)by congruence end;subst args'.
assert(FnEq:fn'=Yh guestFn_rlp_list_to_slices)by congruence;assert(ParamEq:params'=params)by congruence;subst fn' params';rewrite Slices in Call';injection Call' as<- <-;fold second in End';rewrite Body in End';injection End' as<-.
destruct Yfjy as(_b&Fields& ->).
destruct(Fields F first b Logic.I Path2)as(nf&Name&NF).
assert(NF2:Ya second(strlit "nfields")nf)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Name).
assert(Lst:FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord n]))by(unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(slice_binding_count second pre h n nf Lst NF2 Path3)as CountEq.
destruct Yfjx as(_b&Index& ->).
destruct(Index F second pre Logic.I Path3)as(i&Ki&IB).
assert(J:w2n i<w2n n)by(rewrite CountEq;change(9<=w2n nf<=14)in NF;change(3<=w2n i<=5)in IB;lia).
exists b,pre,tx,h,n,(w2n i);split;[exact Rb|];split;[eapply reached_child;[exact R|apply seq_left_run]|split;[exact Tp|split]].
- rewrite(Slots3 _(or_intror(or_introl eq_refl)));unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(A:Ya pre(strlit "arr")h).
{ apply(slice_binding_array second pre h n(proj1 M2));[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Path3]. }
split;[exact A|split;[rewrite n2w_w2n;exact Ki|split;[exact IB|split;[exact J|split;[|split]]]]].
+intros src bytes base PS LS Base Pos Bound.
pose proof(Yfk5 _ _ _ _ _ _ Path1 tx_outer_slots)as Inputs.
assert(PF:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "p")(or_introl eq_refl));exact PS).
assert(LF:Ya first(strlit "len")bytes)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Inputs(strlit "len")(or_intror(or_introl eq_refl)));exact LS).
pose proof(YbD1 _ _ _ _ _ Path1(proj1 M)tx_before_heap)as Heap.
pose proof(proj1 P)as Cur;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in Cur;rewrite Heap in Cur;unfold heap_key in Cur;rewrite Base in Cur;injection Cur as Eq.
split;[congruence|split;[rewrite Hh;exact Room|exact(Yfk9 F first b src bytes M1 PF LF Pos Bound Path2)]].
+intros p rem V1 V2 Range;cbn[extra.OPT_MMAP]in SliceArgs;rewrite V1,V2 in SliceArgs;injection SliceArgs as Arg.
pose proof Look as Known;rewrite(proj1 Mb)in Known.
destruct(materialized_slices b mid args params sh h f sp' p rem _ Mb Pb Ob Range ltac:(congruence)Known Slices)as(num&Num&Rows);injection Num as<-.
apply(Yfjc second pre tx h(w2n n) (Yac h(n2w(w2n n*16)))f sp' _ _ M2 P2 O2);[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|rewrite Hh;exact Room|exact SliceRoom|exact Rows|exact Path3].
+intros lo hi tab Rows Limit.
assert(Al:aligned 3 tx)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
destruct(Yfjh pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as(key&Ret&W&Bounds).
pose proof(f_equal fst(eq_trans Mem1(eq_trans MG2 MG3)):memory t=memory last)as EndMem.
exists key;split;[exact Ret|split;[unfold Yj;now rewrite EndMem|split;[exact Bounds|]]].
intros Is4.
destruct(Yhkf pre last ret tx h(w2n i) (w2n n)lo hi tab hp ff ss Mp End Tp A ltac:(rewrite n2w_w2n;exact Ki)Rows J Limit Al P3 O3 Before)as((tag&NameTag) &Field&Fixed).
assert(Tsecond:Ya second(strlit "tx")tx)by(unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb).
destruct(Yhkc second pre tx _ _ _ M2 Tsecond Al P2 O2 ltac:(now rewrite<-Hp)Path3)as(Header&Local).
assert(TagB:Ya b(strlit "t")tag).
{ unfold Ya in NameTag|-*;rewrite Local in NameTag;unfold second in NameTag;cbn[set_var set_locals locals]in NameTag;now rewrite FLOOKUP_UPDATE in NameTag. }
pose proof(Yhka first b tx tag(proj1 M1)Path2 Tb TagB)as Published.
assert(Eq:tag=n2w 4).
{ unfold Yj in Is4;rewrite EndMem in Is4.
change(Yj last tx 0=Word(n2w 4))in Is4;rewrite Field,Header in Is4.
change(memory mid(tx+n2w 0)%w=Word(n2w 4))in Is4.
rewrite BelowSlice in Is4 by(rewrite Yo by(pose proof(w2n_lt hp);lia);rewrite Hh;change(w2n(n2w 400:word 64))with 400 in Room;lia).
change(Yj b tx 0=Word(n2w 4))in Is4;rewrite Published in Is4;now injection Is4. }
subst tag;destruct(Fixed NameTag)as(key' &_&W' &Lower&Upper);rewrite W in W';injection W' as<-;auto.
Qed.
Theorem Yhkh {F}(s t:state 64 F)ret src bytes base:mapped s ->Y7 s ->Ya s(strlit "p")src ->Ya s(strlit "len")bytes ->Yn s base ->0<w2n bytes ->w2n src+w2n bytes<=w2n base ->evaluate(YzL,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord base/\Yj t base 152=panSem.Word key/\ (key=n2w 0 \/w2n src<=w2n key/\w2n key+27<=w2n src+w2n bytes+7) /\ (Yj t base 0=Word(n2w 4) ->w2n src<=w2n key).
Proof.
intros M A P L H Pos Fit Run;destruct(Yhkg s t ret M A Run)as(b&pre&tx&arr&n&j&_&_&_&_&_&_&_&_&Origin&Cells&Read).
destruct(Origin src bytes base P L H Pos ltac:(pose proof(w2n_lt base);lia))as(-> &Room&flag&data&sz&tail&Top&Lower&End).
assert(V1:eval b(RField 1(Var Local(strlit "top")))=Some(ValWord data))by(cbn[eval];rewrite Top;reflexivity).
assert(V2:eval b(RField 2(Var Local(strlit "top")))=Some(ValWord sz))by(cbn[eval];rewrite Top;reflexivity).
set(limit:=w2n src+w2n bytes+7).
assert(Small:limit<dimword 64)by(unfold limit;pose proof(w2n_lt arr);lia).
assert(Cast:w2n(n2w limit:word 64)=limit)by(rewrite w2n_n2w,N.mod_small;auto).
destruct(Read _ _(n2w limit)(Cells data sz V1 V2 ltac:(lia))ltac:(rewrite End,Cast;reflexivity||lia))as(key&Ret&W&Bounds&Typed).
exists key;split;[exact Ret|split;[exact W|split;[|intro Tag;destruct(Typed Tag);lia]]];destruct Bounds as[Z|(D&E)];[left;exact Z|right;rewrite Cast in E;split;[lia|exact E]].
Qed.
End QcFi.
Module QcFj.
Import Qae QbJd.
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
Import QhO Qa1 QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas Qaz QtE QbJ Q9j Qmr QcFi.
Local Lemma Yhki {F}(en:state 64 F)name body pc params sh(p len:word 64):FLOOKUP Yi name=Some([(strlit "p",One);(strlit "len",One)],(body,One)) ->lookup_code Yi name[ValWord p;ValWord len]=Some(pc,(params,sh)) ->Ya(set_locals params en)(strlit "p")p/\Ya(set_locals params en)(strlit "len")len.
Proof. intros Fn;unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];split;reflexivity|discriminate]. Qed.
Lemma Yhkj {F}(s t:state 64 F)len rv:Ya s(strlit "len")len ->evaluate(YzL,s)=(Some(panSem.Return rv),t) ->0<w2n len.
Proof.
intros Len Run;destruct(N.eq_dec(w2n len)0)as[Zero|Pos];[|lia].
assert(Eq:len=n2w 0)by(rewrite<-(n2w_w2n len),Zero;reflexivity);subst len.
lazymatch eval hnf in YzL with Seq ?p ?q=>destruct(YdE p q s t rv(QhO.YNX(fun _=>false)(fun _=>False)ltac:(intros;discriminate)p eq_refl)Run)as(u&Guard&_)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Len in Guard.
change(evaluate(Raise(strlit "TxErr")(Const(n2w 1)),s)=(None,u))in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;repeat match type of Guard with context[match ?x with _=>_ end]=>destruct x in Guard end;discriminate.
Qed.
Theorem Yhkk {F}(s t:state 64 F)rv p len base:mapped s ->Y7 s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->w2n p+w2n len<=w2n base ->evaluate(Ym3,s)=(Some(panSem.Return rv),t) ->exists key,rv=ValWord base/\Yj t base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7) /\ (Yj t base 0=Word(n2w 4) ->w2n p<=w2n key).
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
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YzL,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(evaluate(YzL,set_locals ls(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
assert(Vs:vs=[ValWord p;ValWord len]).
{ cbn[extra.OPT_MMAP eval caller set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE,P,Len in Args;injection Args;auto. }
subst vs;rewrite C in L.
destruct(Yhki(dec_clock caller)_ _ _ _ _ p len Fn L)as(Pin&Lin).
destruct(Aren)as(hp&fp&sp&Ptr&Ord).
assert(Ain:Y7(set_locals ls(dec_clock caller)))by(exists hp,fp,sp;exact(conj Ptr Ord)).
exact(Yhkh(set_locals ls(dec_clock caller))child _ p len base M Ain Pin Lin H(Yhkj _ _ _ _ Lin Call)Fit Call).
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
Theorem Yhkl {F}(s t:state 64 F)rv p len base:mapped s ->Y7 s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Yn s base ->w2n p+w2n len<=w2n base ->evaluate(Ym3,s)=(Some(panSem.Return rv),t) ->exists key,rv=ValWord base/\Yj t base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n p+w2n len+7).
Proof.
intros M Aren P Len H Fit Run;destruct(Yhkk s t rv p len base M Aren P Len H Fit Run)as(key&V&W&B&_);exists key;auto.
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
Import QN QT QU QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX.
Import extra.
Import QaVC QaTp QgJ QhI Qdc.
Import asm.
Import lemmas.
Definition Yhkm:exp 64:=Op Add[loc "ptxs";scaled_index].
Definition Yhkn:exp 64:=Op Add[loc "ptxs";scaled_index;panLang.Const(n2w 8)].
Lemma Yhko {F}(s:state 64 F)arr n j pl vs:Ya s(strlit "ptxs")arr ->Ya s(strlit "i")(n2w j) ->j<n ->Ycha s arr n pl ->extra.OPT_MMAP(eval s)decode_args=Some vs ->exists p len,vs=[ValWord p;ValWord len] /\w2n p+w2n len+8<=w2n pl.
Proof.
intros Arr I J Rows Args;destruct(Rows j J)as(p&len&P&L&_&Range).
assert(Pa:eval s Yhkm=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(Yvc s _ _ arr(n2w j)16 Arr I);unfold YgW;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
assert(La:eval s Yhkn=Some(ValWord(Ypl arr j))).
{ cbn[Yhkn scaled_index loc eval extra.OPT_MMAP];rewrite Arr,I;change(Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(Ypl arr j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold Ypl;rewrite N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One Yhkm;panLang.Load One Yhkn]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yhkm))as[a|]eqn:A;[|discriminate];destruct(eval s(panLang.Load One Yhkn))as[b|]eqn:B;[|discriminate].
pose proof(Ycfo s _ _ _ _ Pa P A)as ->;pose proof(Ycfo s _ _ _ _ La L B)as ->;injection Args as<-;exists p,len;auto.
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
Import QN QT QQ Qac QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX Qmr QaX QbE QIZ.
Theorem Yhkp {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLa u ->exists iter ls rv last,reached QG.entry_call start YdM iter/\reached YdM iter YLa u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Ym3 ls One/\ evaluate(Ym3,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ FLOOKUP(locals u)(strlit "tx")=Some rv/\ globals u=globals last/\memory u=memory last/\memaddrs u=memaddrs last/\ FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(YeO _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(YlU[seq_second;seq_first]Ycoc _ _ _ _ _ YLa iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym3,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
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
Import QZ Qae QN QT QU QQ Qac QG QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX Qmr QaX.
Import extra.
Import Qan QDM QcFj QcFk QQK QcFl.
Theorem Yhkq {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLa u -> (forall iter,reached QG.entry_call start YdM iter ->reached YdM iter YLa u ->YzC iter) ->exists iter p len base key,reached YdM iter YLa u/\reached QG.entry_call start YdM iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\ (Yj u base 0=Word(n2w 4) ->w2n p<=w2n key) /\w2n YG<=w2n base/\exists next fp sp,YaH u next fp sp/\YbA next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(QcFl.Yhkp start u M R)as(iter&ls&rv&last&At&Path&Enter&Run&Tx&G&Mem&Dom&I).
destruct(Bounds iter At Path)as(arr&n&j&pl&base&Arr&Ord&J&Rows&Aren&Hp&Fit).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct Enter as(vs&Args&L&Tick);destruct(Yhko iter arr n j pl vs Arr Ord J Rows Args)as(p&len& -> &End).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym3,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in L.
destruct(QcFj.Yhki(dec_clock iter)_ _ _ _ _ p len Fn L)as(P&Len).
assert(Ain:Y7(set_locals ls(dec_clock iter)))by(destruct Aren as(h&f&sp&Gs&Regions);exists h,f,sp;exact(conj Gs Regions)).
destruct(Yhkk(set_locals ls(dec_clock iter))last rv p len base Mi Ain P Len Hp ltac:(lia)Run)as(key& -> &Cell&Safe&Typed).
destruct Aren as(old&fp&sp&Ptr&OrdA);unfold Yn in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
destruct(Rows j J)as(q&bytes&_&_&Low&High).
destruct(Ycpo(set_locals ls(dec_clock iter))last old fp sp _(n2w 0)Mi Ptr OrdA ltac:(change(0+8<=w2n old);lia)Run)as(next&Last&OrdN&Room&_).
exists iter,p,len,old,key;split;[exact Path|];split;[exact At|split;[exact Args|split;[apply Ptr|split;[exact Tx|split;[unfold Yj in*;rewrite Mem;exact Cell|]]]]].
split;[destruct Safe as[Zero|Range];[left;exact Zero|right;split;[lia|split;lia]]|split;[unfold Yj;rewrite Mem;exact Typed|split;[lia|]]].
exists next,fp,sp;split;[unfold YaH;rewrite G;exact Last|auto].
Qed.
Theorem Yhkr {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLa u -> (forall iter,reached QG.entry_call start YdM iter ->reached YdM iter YLa u ->YzC iter) ->exists iter p len base key,reached YdM iter YLa u/\reached QG.entry_call start YdM iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base/\w2n key+20<=w2n p+w2n len) /\ w2n YG<=w2n base/\exists next fp sp,YaH u next fp sp/\YbA next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Yhkq start u M R Bounds)as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&_&Rest).
exists iter,p,len,base,key;exact(conj Path(conj At(conj Args(conj Hp(conj Tx(conj Cell(conj K Rest))))))).
Qed.
Theorem Yhks {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YLa u -> (forall iter,reached QG.entry_call start YdM iter ->reached YdM iter YLa u ->YzC iter) ->exists iter p len base key,reached YdM iter YLa u/\reached QG.entry_call start YdM iter/\ extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] /\Yn iter base/\ Ya u(strlit "tx")base/\Yj u base 152=panSem.Word key/\ (key=n2w 0 \/w2n p<=w2n key/\w2n key+27<=w2n base) /\ w2n YG<=w2n base/\exists next fp sp,YaH u next fp sp/\YbA next fp sp/\w2n base+400<=w2n next.
Proof.
intros M R Bounds;destruct(Yhkr start u M R Bounds)as(iter&p&len&base&key&Path&At&Args&Hp&Tx&Cell&K&Rest).
exists iter,p,len,base,key;split;[exact Path|split;[exact At|split;[exact Args|split;[exact Hp|split;[exact Tx|split;[exact Cell|]]]]]].
split;[destruct K as[Zero|(Low&High&_)];auto|exact Rest].
Qed.
End QcFm.
Module QcFn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ QN QT QU QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX.
Import extra.
Import Qan.
Definition Yhkt {F}(s:state 64 F)tx key:=Ya s(strlit "tx")tx/\Yj s tx 152=panSem.Word key/\ (key=n2w 0 \/w2n key+27<=w2n tx) /\w2n YG<=w2n tx/\ exists hp fp sp,YaH s hp fp sp/\YbA hp fp sp/\w2n tx+400<=w2n hp.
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
Import QN QT QU QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX.
Import extra.
Import Qdc.
Lemma Yhku {F}(s en:state 64 F)tx:code s=Yi ->Ya s(strlit "tx")tx ->child_run YLa s Yag en ->Ya en(strlit "tx")tx.
Proof.
intros C Tx Edge;unfold YLa in Edge;inversion Edge;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_)end.
cbn[extra.OPT_MMAP loc eval]in A;rewrite Tx in A;destruct(FLOOKUP(locals s)(strlit "i"))as[i|]in A;[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yag,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
reflexivity.
Qed.
End QcFo.
Module QcFp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QZ Qae QN QT QU QQ Qac QG QJ Qak Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX.
Import extra.
Import QaTp QhI.
Import asm.
Import lemmas.
Import QaJ QcFm QcFk QQK QVe QcFn QcFo Qan.
Lemma Yhkv {F}(s:state 64 F)p len:YzC s ->extra.OPT_MMAP(eval s)decode_args=Some[ValWord p;ValWord len] ->w2n YG<=w2n p.
Proof.
intros(arr&n&j&pl&base&Arr&I&J&Rows&_)Args.
destruct(Rows j J)as(ptr&size&P&L&Floor&Range).
assert(Pa:eval s Yhkm=Some(ValWord(arr+n2w(16*j))%w)).
{ change(eval s(indexed_address(strlit "ptxs")(strlit "i")16)=Some(ValWord(arr+n2w(16*j))%w));rewrite(Yvc s _ _ arr(n2w j)16 Arr I);unfold YgW;rewrite word_mul_n2w,N.mul_comm;reflexivity. }
change(extra.OPT_MMAP(eval s)[panLang.Load One Yhkm;panLang.Load One Yhkn]=Some[ValWord p;ValWord len])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yhkm))as[a|]eqn:A;[|discriminate].
destruct(eval s(panLang.Load One Yhkn))as[b|];[|discriminate].
rewrite(Ycfo s _ _ _ _ Pa P A)in Args;injection Args as ->_;exact Floor.
Qed.
Theorem Yhkw {F}(start en:state 64 F)lower(floor:N):mapped start ->reached QG.entry_call start Yag en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\forall hp,Yn iter hp ->floor<=w2n hp) ->exists tx key,floor<=w2n tx/\Yhkt en tx key/\aligned 3 tx/\(key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros M R Cut Bounds;destruct(Ycoj start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(OnPath:forall iter,reached QG.entry_call start YdM iter ->reached YdM iter YLa u ->YzC iter/\forall hp,Yn iter hp ->floor<=w2n hp).
{ intros iter Site To;apply Bounds;[pose proof(Yay _ _ _ _ To);lia|exact Site]. }
destruct(Yhks start u M At(fun iter Site To=>proj1(OnPath iter Site To)))as(iter&p&len&tx&key&To&Site&Args&Hp&Tx&Cell&K&Low&hp&fp&sp&Ptr&Ord&Fit).
destruct(OnPath iter Site To)as(Bd&Size).
pose proof(Yhkv iter p len Bd Args)as Floor.
assert(Al:aligned 3 tx).
{ destruct Bd as(arr&n&j&pl&base&_&_&_&_& (h&f&sp0&P&O) &_).
unfold Yn in Hp;rewrite(proj1 P)in Hp;injection Hp as<-;exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))). }
exists tx,key;split;[exact(Size tx Hp)|];split;[|split;[exact Al|]];[|destruct K as[Zero|Range];[left;exact Zero|right;lia]].
split;[exact(Yhku u en tx(proj1(path_mapped _ _ _ _ M At))Tx Edge)|].
split;[unfold Yj in*;rewrite Mem;exact Cell|split;[destruct K;[now left|right;lia]|split;[exact Low|]]].
exists hp,fp,sp;split;[unfold YaH;rewrite G;exact Ptr|auto].
Qed.
Theorem Yhkx {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yag en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->Ya en(strlit "tx")tx ->Yj en tx 152=panSem.Word(n2w 0) ->Yj en tx 0<>panSem.Word(n2w 4).
Proof.
intros M R Cut Input Name Zero Is4.
destruct(Ycoj start en M R)as(u&At&Edge&G&Mem&Dom&I).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
assert(Bounds:forall iter,reached QG.entry_call start YdM iter ->reached YdM iter YLa u ->YzC iter).
{ intros iter Site To;apply Input;[pose proof(Yay _ _ _ _ To);lia|exact Site]. }
destruct(Yhkq start u M At Bounds)as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&_&Typed&_).
pose proof(Yhku u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Bound.
unfold Ya in Name,Bound;rewrite Name in Bound;injection Bound as<-.
unfold Yj in Zero,Is4,Cell,Typed;rewrite Mem in Zero,Is4.
rewrite Zero in Cell;injection Cell as<-.
specialize(Typed Is4);pose proof(Yhkv iter p len(Bounds iter Site To)Args)as Floor.
change(w2n p<=0)in Typed;change(w2n YG)with 2701132496 in Floor;lia.
Qed.
End QcFp.
Module QcFq.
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
Import QbX QaX QVQ QaR QbN Qab Qai QLP Qw9 QiG Qpb QS5 Qcb.
Import alignment.
Import QoT QcFp QcFn QQK Qan.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Ygp first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Lemma Yhky iter:reached QG.entry_call start YdM iter ->lower<=clock iter ->guard iter.
Proof.
intros At Cut;destruct(YkQ _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(Ycob start head M Loop)as(init&j&R&Hist).
apply(YevL first bo arr pl rows n bs ws head(dec_clock head)eq_refl).
refine(Yeek start lower guard(YevL first bo arr pl rows n bs ws)_ Body init head j M R Hist _(Seed init R)).
- intros u v rv Site Run T(Mu& [Out Cat] &Word&Rows).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
destruct(Yei7 start u v lower bs pl rows n bo arr ws rv M B U P T Site Run(Cat ws eq_refl)Rows)as(E&End).
split;[exact(YI _ _ _ _ Run Mu)|split;[split|exact(conj(eq_trans E Word)End)]].
+exact(YeXy start u v lower rv bo arr(n2w 0)M B U P ltac:(lia)Site Run Out).
+intros c C;exact(Ye9x start u v lower rv bo arr pl rows n bs c M B U P T Site Run(Cat c C)).
- change(lower<=clock head-1)in Cut;lia.
Qed.
Theorem Yhkz en:reached QG.entry_call start Yag en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->exists tx key,w2n arr+128<=w2n tx/\Yhkt en tx key/\aligned 3 tx/\ (key=n2w 0 \/w2n YG<=w2n key).
Proof.
intros At Cut Input;apply(Yhkw start en lower _ M At Cut).
intros iter Time Site;split;[exact(Input iter Time Site)|].
destruct(Yhky iter Site Time)as(_& [Out _] &_).
destruct Out as(h&buf&block&tab&_&_&_&_& (_&_& (top&Ptr&Bound) &_) &_).
intros hp H;unfold Yn in H;rewrite Ptr in H;injection H as<-;lia.
Qed.
End Guarded.
End QcFq.
Module QcFr.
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
Import QbX QaX QVQ QaR Qab Qai Qw9 QiG.
Import alignment.
Import QoT QcFq.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Ygp first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
End Guarded.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaZ Q4B Qaa QQ QZ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 QaM QaH Qgv QfC Qas Qaz QtE QbJ Qmr QhC Qcz QTx Qa5m Qf1.
Import alignment.
Import QaX Qj6 QbJa Qb3d QdA Qa5l.
Definition Yhl0:=Call(Some(None,None))(strlit "memzero")[Var Local tx_key;Const(n2w 400)]:prog 64.
Definition Yhl1 off k:=Store(increment tx_key(n2w off))(Var Local k):prog 64.
Example clear_to_extent:YQ3=Seq Yhl0(Seq(Yhl1 384(strlit "p"))(Seq(Yhl1 392(strlit "len"))Yfja)).
Proof. reflexivity. Qed.
Theorem Yhl2 {F}(s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->evaluate(Yhl0,s)=(None,t) ->globals t=globals s/\locals t=locals s/\YauV t tx 50.
Proof.
intros M A O T Al Fit E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&v&mid&Args&Look&Run&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
destruct(Y65 s mid 400 tx pc ls sh v ltac:(vm_compute;reflexivity)eq_refl(proj1 M)Look Al ltac:(pose proof(w2n_lt hp);lia)Run)as(G&_).
split;[exact G|split;[reflexivity|]].
unfold lookup_code in Look;rewrite(proj1 M),YYs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
refine(Yaug 400(set_locals(FEMPTY|++ [(strlit "dst",ValWord tx);(strlit "n",ValWord(n2w 400))])(dec_clock s))mid tx v ltac:(vm_compute;reflexivity)eq_refl _ _ Al ltac:(pose proof(w2n_lt hp);lia)Run).
Unshelve. all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "dst",ValWord tx) |+ (strlit "n",ValWord(n2w 400)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yhl3 {F}(s b:state 64 F)tx hp fp sp ptr len:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->Ya s(strlit "p")ptr ->Ya s(strlit "len")len ->caller_path(Yfu "lst")YbD0 b YQ3 s ->forall off,off=208 \/off=216 ->Yj b tx off=panSem.Word(n2w 0).
Proof.
intros M A O T Al Fit Ptr Len Path off Which;rewrite clear_to_extent in Path.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(u&Clear&Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(v&PutP&Q1).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(w&PutN&Tail).
destruct(Yhl2 s u tx hp fp sp M A O T Al Fit Clear)as(Gu&Lu&Zero).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite Lu;exact T).
assert(Pu:Ya u(strlit "p")ptr)by(unfold Ya;rewrite Lu;exact Ptr).
destruct(YbS u v _(Var Local(strlit "p"))_ ptr(Ybh _ _ _(n2w 384)Tu)Pu PutP)as(_&_&Kp).
destruct(Ybl _ _ _ _ PutP)as(Lv&Gv).
assert(Tv:Ya v tx_key tx)by(unfold Ya;rewrite Lv;exact Tu).
assert(Nv:Ya v(strlit "len")len)by(unfold Ya;rewrite Lv,Lu;exact Len).
destruct(YbS v w _(Var Local(strlit "len"))_ len(Ybh _ _ _(n2w 392)Tv)Nv PutN)as(_&_&Kn).
destruct(Ybl _ _ _ _ PutN)as(Lw&Gw).
assert(Tw:Ya w tx_key tx)by(unfold Ya;rewrite Lw;exact Tv).
assert(Aw:YaH w hp fp sp)by(unfold YaH;rewrite Gw,Gv,Gu;exact A).
assert(Mw:mapped w)by exact(YI _ _ _ _ PutN(YI _ _ _ _ PutP(YI _ _ _ _ Clear M))).
destruct(YfM _ _ _ _ _ Tail)as(z&Run&Same).
destruct(Yfjb w z tx hp fp sp Mw Aw O Tw ltac:(intros x sh Bad;discriminate)Fit Run)as(_&Keep).
assert(Off:w2n(tx+n2w off)%w=w2n tx+off)by(apply Yo;pose proof(w2n_lt hp);lia).
unfold Yj;rewrite<-(f_equal fst Same:memory z=memory b),(Keep(tx+n2w off)%w ltac:(lia)ltac:(lia)),Kn,Kp.
- destruct Which as[->| ->];[exact(Zero 26 ltac:(lia))|exact(Zero 27 ltac:(lia))].
- intro E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(pose proof(w2n_lt hp);lia);lia.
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
Import Qam QN QT.
Open Scope N_scope.
Import QU QaN Qak Qa4 QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ Qfv Qaj Qba QZ.
Import Parameters SourceSemantics.
Import Qad Qax ProtectedGlobal.
Import Q6F Q7U QWH Qa6 QaM Qgv QhP QfC Qas Q52 QtE QbJ Q9j QAo Qmr Qa0b QxW QaWP QaO Qb3d Q1B.
Example nfields_range:pvrange(strlit "nfields")(Yfu "lst")YQ3 0 18446744073709551615=Some(9,14).
Proof. vm_compute;reflexivity. Qed.
Import QcFs.
Theorem Yhl4 {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaH s hp0 fp0 sp0 ->YbA hp0 fp0 sp0 ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(YzL,s)=(Some(panSem.Return rv),t) ->exists(second last:state 64 F)tx h cnt fp sp,(forall off,off=208 \/off=216 ->Yj second tx off=panSem.Word(n2w 0)) /\reached YzL s YKq second/\ evaluate(YKq,second)=(Some(panSem.Return rv),last) /\Yx t=Yx last/\mapped second/\ Ya second(strlit "tx")tx/\w2n tx+400<=w2n h/\ FLOOKUP(locals second)(strlit "lst")=Some(panSem.RStruct[ValWord h;ValWord cnt]) /\ Ysv second h(w2n cnt)(w2n src)(w2n src+w2n n) /\w2n src+w2n n<=w2n h/\ YaH second(Yac h(n2w(w2n cnt*16)))fp sp/\YbA(Yac h(n2w(w2n cnt*16)))fp sp/\ w2n h+w2n cnt*16<=w2n(Yac h(n2w(w2n cnt*16))) /\ (forall w,Ya second(strlit "nfields")w ->9<=w2n w<=14).
Proof.
intros M P0 O0 Ps Ls Room E.
assert(Arenas:Y7 s)by(exists hp0,fp0,sp0;split;[exact P0|exact O0]).
assert(Nz:n<>n2w 0).
{ destruct rlp_decoder_shape as(er&ea&shb&eb&Sh);pose proof E as E0;rewrite Sh in E0.
destruct(YNV _ _ _ _ _ _ _ E0)as(G0&_);intro Z;subst n.
cbn[eval]in G0;unfold Ya in Ls;rewrite Ls in G0;cbn[ValWord asm.word_cmp]in G0.
rewrite bool_decide_eq_true_2 in G0 by reflexivity;injection G0 as G0;vm_compute in G0;discriminate G0. }
destruct decoder_prefix_checks as(First&Second&Third&Heap2&Heap3).
destruct(Yg9 _ _ _ _ tx_alloc_keys _ _ _ _ _(reached_root _ s)E)as(a&z&Path1&R1&Slots1&Bind1).
destruct(Ysm _ _ _ _ _ Path1 _ _ Bind1)as(end1&End1&Mem1);rewrite E in End1;injection End1 as<-.
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path1 First M Arenas)as(tx&fp&sp&P&O).
pose proof(YbD1 _ _ _ _ _ Path1(proj1 M)tx_alloc_heap)as H0.
assert(Htx:tx=hp0).
{ pose proof(proj1 P)as H;change(FLOOKUP(globals a)heap_key=Some(ValWord tx))in H;rewrite H0 in H;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord tx))in H;rewrite(proj1 P0)in H;injection H;auto. }
subst tx.
assert(Ma:mapped a)by(split;[rewrite(Ymf _ _ _ _ R1);apply M|rewrite(YbJ _ _ _ _ R1);apply M]).
assert(Pa:Ya a(strlit "p")src)by(unfold Ya;rewrite(Slots1 _(or_introl eq_refl));exact Ps).
assert(La:Ya a(strlit "len")n)by(unfold Ya;rewrite(Slots1 _(or_intror(or_introl eq_refl)));exact Ls).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ R1 Bind1)as(vs&pc&ls&rt&v&allocated&z1&Args&L&_&Alloc&R2&Tail).
cbn[OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ma)in L.
destruct(YAp _ _ _ _(dec_clock a)allocated hp0 fp sp v(proj1 Ma)P O L Alloc)as(-> &RoomT&P1&O1&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in*end.
assert(M1:mapped first)by exact(YI _(set_locals ls(dec_clock a))_ _ Alloc Ma).
assert(T1:Ya first(strlit "tx")hp0)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(P1p:Ya first(strlit "p")src)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pa).
assert(L1p:Ya first(strlit "len")n)by(unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact La).
destruct(Yg9 _ _ _ _ slices_decoder_path _ _ _ _ _ R2 Tail)as(b&z2&Path2&Rb&Slots&Bind2).
assert(Zero:forall off,off=208 \/off=216 ->Yj b hp0 off=panSem.Word(n2w 0)).
{ refine(Yhl3 first b hp0(Yac hp0(n2w 400))fp sp src n M1 P1 O1 T1(proj1(proj2(proj2(proj2(proj2(proj2 O))))))_ P1p L1p Path2).
exact RoomT. }
assert(Mb:mapped b)by(split;[rewrite(Ymf _ _ _ _ Rb);apply M|rewrite(YbJ _ _ _ _ Rb);apply M]).
destruct(YbCa _ _ _ _ _ _(@YbCw F)Path2 Second M1(ex_intro _ _(ex_intro _ _(ex_intro _ _(conj P1 O1)))))as(h&f&sp' &Pb&Ob).
pose proof(YbD1 _ _ _ _ _ Path2(proj1 M1)Heap2)as H1.
assert(Hh:h=Yac hp0(n2w 400)).
{ pose proof(proj1 Pb)as H;change(FLOOKUP(globals b)heap_key=Some(ValWord h))in H;rewrite H1 in H;change(FLOOKUP(globals allocated)(strlit "heap_ptr")=Some(ValWord h))in H;rewrite(proj1 P1)in H;injection H;auto. }
assert(Tb:Ya b(strlit "tx")hp0)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact T1).
pose proof(YfXA(strlit "nfields")_ _ _ _ _ Path2 0 18446744073709551615 9 14 nfields_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as NFb.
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
pose proof(YUh _ _ _ _ Q9 slices_marked)as ->.
pose proof(guard_skip _ _ _ _ _ Gd)as ->.
assert(Pu1:Ya u1(strlit "p")src)by(unfold Ya;rewrite(QaO.Ybf _ _ Fp _ _ _ Mz Logic.I);exact P1p).
assert(Lu1:Ya u1(strlit "len")n)by(unfold Ya;rewrite(QaO.Ybf _ _ Fl _ _ _ Mz Logic.I);exact L1p).
destruct(Ybl _ _ _ _ St1)as(K1&_);destruct(Ybl _ _ _ _ St2)as(K2&_).
destruct(Ybl _ _ _ _ St3)as(K3&_).
assert(Mu3:mapped u3)by exact(YI _ _ _ _ St2(YI _ _ _ _ St1(YI _ _ _ _ Mz M1))).
lazymatch type of Disp with evaluate(_,?st)=_=>set(x:=st)in Disp end.
assert(Px:Ya x(strlit "p")src)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Pu1).
assert(Lx:Ya x(strlit "len")n)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,K2,K1;exact Lu1).
destruct(Yemx x y src n g1 rest1 g2 er ea Mu3 Px Lx Fr Disp)as(st&rm&tv&Ty&Fs&Cases).
assert(Tb2:FLOOKUP(locals y2)(strlit "top")=Some tv)by(rewrite K3;exact Ty).
pose proof(w2n_lt hp0)as Hfit.
assert(Ends:w2n st+w2n rm=w2n src+w2n n/\w2n src<=w2n st).
{ assert(N1:1<=w2n n)by(destruct(N.eq_dec(w2n n)0)as[Z|];[exfalso;apply Nz;rewrite<-(n2w_w2n n),Z;reflexivity|lia]).
destruct Cases as[(-> & ->)|(-> & ->)];[|split;lia].
rewrite Yo by lia.
rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;split;lia. }
destruct(YaAu st rm tv Fs ltac:(lia))as(flag&ta&tm& -> &Lo&Sum).
  destruct(Yzo _ _ _ _ _ _ _ _ _ _ Rb Bind2)as(args&fn&params&sh&out&mid&z3&SliceArgs&Look&_&Slices&R3&Body).
cbn[extra.OPT_MMAP eval]in SliceArgs;rewrite Tb2 in SliceArgs;cbn in SliceArgs;injection SliceArgs as<-.
pose proof Look as Look';change YbAx with(strlit "rlp_list_to_slices")in Look';unfold lookup_code in Look';rewrite(proj1 Mb),slices_lookup in Look'.
destruct(_&&_)%bool in Look';[injection Look' as<- <- <-|discriminate Look'].
lazymatch type of Slices with evaluate(_,?st)=_=>set(c:=st)in Slices end.
assert(Pc:Ya c(strlit "p")ta)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c(strlit "len")tm)by(unfold c,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
subst h;change(w2n(n2w 400:word 64))with 400 in RoomT.
destruct(Ycls c mid _ f sp' ta tm out Mb Pb Ob Pc Lc ltac:(lia)Slices)as(cnt& -> &D).
destruct(YbBD c mid _ f sp' _ Mb Pb Ob Slices)as(cnt' &Eq&_&SliceRoom&P2&O2& (_&_&Old) &_).
injection Eq as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(second:=st)in*end.
assert(M2:mapped second)by exact(YI _ c _ _ Slices Mb).
destruct(Ysm _ _ _ _ _ Path2 _ _ Bind2)as(ex2&E2&MG2);rewrite Tail in E2;injection E2 as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind1)as(vs' &pc' &ls' &rt' &v' &mid' &z' &A' &L' &Call' &Tail' & ->).
cbn[OPT_MMAP eval]in A';injection A' as<-;rewrite(proj1 Ma),L in L';injection L' as<- <- <-;rewrite Alloc in Call';injection Call' as<- <-;fold first in Tail';rewrite Tail in Tail';injection Tail' as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Bind2)as(args' &fn' &params' &sh' &out' &mid' &z' &A' &L' &Call' &End' & ->).
cbn[extra.OPT_MMAP eval]in A';rewrite Tb2 in A';cbn in A';injection A' as<-.
rewrite(proj1 Mb)in L',Look;rewrite Look in L';injection L' as<- <- <-.
pose proof(eq_trans(eq_sym Call')Slices)as Same;injection Same as -> ->;fold second in End';rewrite Body in End';injection End' as<-.
exists second,z3,hp0,(Yac hp0(n2w 400)),cnt,f,sp';split.
{ intros off Qoff;change(memory mid(hp0+n2w off)%w=panSem.Word(n2w 0)).
rewrite Old;[exact(Zero off Qoff)|rewrite Yo by(pose proof(w2n_lt(Yac hp0(n2w 400)));lia);lia]. }
split;[exact R3|split;[exact Body|split;[exact(eq_trans Mem1 MG2)|split;[exact M2|]]]].
split;[unfold second,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tb|].
split;[lia|split;[unfold second;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
assert(W1:w2n src<=w2n ta)by lia;assert(W2:w2n ta+w2n tm<=w2n src+w2n n)by lia.
split;[exact(Yemy second _ _ _ _ _ _ D W1 W2)|split;[lia|split;[exact P2|split;[exact O2|split;[exact SliceRoom|]]]]].
intros w W;apply NFb;unfold second,Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact W.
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
Import QN QT.
Open Scope N_scope.
Import QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ QQ Qc8 QhI QZ.
Import Parameters SourceSemantics.
Import QYB Qad Qax ProtectedGlobal.
Import Q6F Q7U QWH Qa6 QaM QaH QnP.
Lemma Yhl5 p i:w2n p+w2n i*24+24<=dimword 64 -> (YgW p i 24+n2w 8)%w<>(YgW p i 24+n2w 0)%w/\(YgW p i 24+n2w 16)%w<>(YgW p i 24+n2w 0)%w.
Proof.
intros Room;pose proof(YbBa p i 0 Room ltac:(lia))as A0;pose proof(YbBa p i 8 Room ltac:(lia))as A8;pose proof(YbBa p i 16 Room ltac:(lia))as A16.
split;intro Eq;[rewrite Eq in A8|rewrite Eq in A16];lia.
Qed.
  Lemma Yhl6 {F} (s t:state 64 F)p i addr keys count:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->Ya s(strlit "keys")keys ->eval s YXi=Some(ValWord count) ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YbAV,s)=(None,t) ->memory t(YgW p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros P I Address Keys Count Room E;destruct(YdV _ _ _ _ _ _ E)as(base&last&A&Rest& ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base)in A;rewrite(Yvc _ _ _ _ _ _ P I)in A;injection A as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Rest)as(u&First&T);destruct(Ya1 _ _ _ _ T)as(v&Second&Remaining).
destruct(Ya1 _ _ _ _ Remaining)as(z&Third&End).
assert(R:Ya start(strlit "rec")(YgW p i 24))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya start(strlit "addr")addr)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(Ybl _ _ _ _ First))as Lu;pose proof(proj1(Ybl _ _ _ _ Second))as Lv.
assert(Ru:Ya u(strlit "rec")(YgW p i 24))by(unfold Ya;rewrite Lu;exact R).
assert(Rv:Ya v(strlit "rec")(YgW p i 24))by(unfold Ya;rewrite Lv;exact Ru).
assert(K:Ya u(strlit "keys")keys)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v YXi=Some(ValWord count))by(rewrite(YbAb v s ltac:(rewrite Lv,Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbS _ _ _(loc "addr")_ addr(Ybh _ _ _(n2w 0)R)Addr First)as(_&W0&_).
destruct(YbS _ _ _(loc "keys")_ keys(Ybh _ _ _(n2w 8)Ru)K Second)as(_&_&F8).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _(n2w 16)Rv)Ct Third)as(_&_&F16).
destruct(YcZ _ _ _ _ End)as(new&_& ->).
destruct(Yhl5 p i Room)as(D8&D16).
change(memory z(YgW p i 24+n2w 0)%w=panSem.Word addr).
rewrite F16 by(intro Eq;apply D16;symmetry;exact Eq);rewrite F8 by(intro Eq;apply D8;symmetry;exact Eq);exact W0.
Qed.
Theorem Yhl7 {F} (s t:state 64 F)p i addr:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YbAU,s)=(None,t) ->memory t(YgW p i 24+n2w 0)%w=panSem.Word addr.
Proof.
intros M P I Address Room E.
destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&Look&Call&Body& ->).
change(OPT_MMAP(eval s)[Panop Mul[YXi;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args.
destruct(eval s YXi)as[[[count]| |]|]eqn:Count;try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU child mid _ _(proj1 M)Size Call)as(base&_&_&_& -> &_&_).
rewrite keys_shape in Body;destruct(YdV _ _ _ _ _ _ Body)as(v&u& [= <-] &Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Both)as(z&Loop&Finish).
assert(K:Ya start(strlit "keys")base)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start YXi=Some(ValWord count))by(rewrite(YbAb start s ltac:(unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
assert(Kept:forall k,QaO.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k)by(intros k Ok;exact(QaO.Ybf k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u(YgW p i 24+n2w 0)%w=panSem.Word addr);apply(Yhl6 z u p i addr base count);try assumption.
- unfold Ya;rewrite(Kept(strlit "recs")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold Ya;rewrite(Kept(strlit "i")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold Ya;rewrite(Kept(strlit "addr")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold Ya;rewrite(Kept(strlit "keys")eq_refl);exact K.
- rewrite(YbAb z start(Kept YbAS eq_refl));exact Ns.
Qed.
Import Qa0a QxW QaWP QbJN Qas.
Lemma Yhl8 {F} g eid arg tail(s t:state 64 F):evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(None,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;auto.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
Definition Yhl9(off:N):exp 64:=if off=?0 then Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]else Op asm.Add[RField 0(Var Local(strlit "lst"));Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w off)].
Definition YhlA:list(exp 64):=[panLang.Load One(Yhl9 0);panLang.Load One(Yhl9 8)].
Example outer_shape:exists sh1 e1 a1 sh2 e2 a2 sh4 sla sh5 soa,YGX=DecCall(strlit "it")sh1(strlit "rlp_item")YhlA(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "it")))(panLang.Const(n2w 1)))(Raise e1 a1)panLang.Skip) (DecCall(strlit "ent")sh2(strlit "rlp_list_to_slices")[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))] (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "ent")))(panLang.Const(n2w 2)))(Raise e2 a2)panLang.Skip) (DecCall(strlit "addr")One(strlit "tx_fixed_bytes")[RField 0(Var Local(strlit "ent"));panLang.Const(n2w 0);panLang.Const(n2w 20)] (DecCall(strlit "sl")sh4(strlit "tx_list_item")sla(DecCall(strlit "slots")sh5(strlit "rlp_list_to_slices")soa YbAU)))))).
Proof. do 10 eexists;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
  Theorem YhlB {F}(s t:state 64 F)hp fp sp p i arr cnt lo hi:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->Ysv s arr(w2n cnt)lo hi ->w2n i<w2n cnt ->hi<=w2n hp ->w2n p+w2n i*24+24<=dimword 64 ->evaluate(YGX,s)=(None,t) ->exists k,memory t(YgW p i 24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi.
Proof.
intros M Ptr O P I Lst Desc Ic Hi Room E.
destruct outer_shape as(sh1&e1&a1&sh2&e2&a2&sh4&sla&sh5&soa&Shape);rewrite Shape in E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&Look&Call&Body& ->).
destruct(Desc(w2n i)Ic)as(src&bytes& (Ps&Ls) &Low&_&Span);rewrite n2w_w2n in Ps,Ls.
assert(E0:eval s(Yhl9 0)=Some(ValWord(Yn3 arr i))).
{ cbn[Yhl9 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Yn3,YgW.
change(Some(ValWord(arr+(i*n2w 16+n2w 0))%w)=Some(ValWord(arr+i*n2w 16)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E8:eval s(Yhl9 8)=Some(ValWord(Yn3 arr i+n2w 8)%w)).
{ cbn[Yhl9 N.eqb eval extra.OPT_MMAP];rewrite Lst,I;unfold Yn3,YgW.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w));rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
unfold YhlA in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(Yhl9 0)))as[va|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(Yhl9 8)))as[vb|]eqn:S in Args;[injection Args as<-|discriminate].
destruct(Yhi _ _ _ R)as(a0& ->);destruct(Yhi _ _ _ S)as(b0& ->).
pose proof(Ym0 _ _ _ _ E0 R)as W;rewrite Ps in W;injection W as<-.
pose proof(Ym0 _ _ _ _ E8 S)as W;rewrite Ls in W;injection W as<-.
rewrite(proj1 M)in Look.
destruct(YaAp src bytes val hi(YaAo src bytes pc ls rt(dec_clock s)z val M Look Call)Span ltac:(lia))as(tag&payload&size&total& -> &Above&_&_&_&Fit).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbBP(strlit "rlp_item")_ pc ls rt(set_locals ls(dec_clock s))z _(n2w 0)ltac:(vm_compute;reflexivity)Look M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(st1:=st)in Body end.
destruct(Yhl8 _ _ _ _ _ _ Body)as(_&Body1).
destruct(Yhl _ _ _ _ _ _ _ Body1)as(vs2&pc2&ls2&rt2&val2&z2&u2&Args2&Look2&Call2&Body2& ->).
assert(Ia:FLOOKUP(locals st1)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total]))by(unfold st1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ia in Args2;cbn in Args2;injection Args2 as<-.
assert(C1:code st1=Yi)by exact(proj1 M1).
unfold lookup_code in Look2;rewrite C1,slices_lookup in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pp:Ya c2(strlit "p")payload)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Pl:Ya c2(strlit "len")size)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycls c2 z2 n1 fp sp payload size val2 M1 P1 O1 Pp Pl ltac:(lia)Call2)as(cnt2& -> &D2).
pose proof(YI _ _ _ _ Call2 M1)as M2.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(st2:=st)in Body2 end.
destruct(Yhl8 _ _ _ _ _ _ Body2)as(G2&Body3).
assert(Ea:FLOOKUP(locals st2)(strlit "ent")=Some(panSem.RStruct[ValWord n1;ValWord cnt2]))by(unfold st2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Two:cnt2=n2w 2).
{ cbn[eval]in G2;rewrite Ea in G2;cbn[ValWord asm.word_cmp]in G2;destruct(decide(cnt2=n2w 2))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt2=n2w 2))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G2.
destruct(bool_decide(cnt2=n2w 2))eqn:Z in G2;[apply bool_decide_spec in Z;contradiction|discriminate G2]. }
subst cnt2.
destruct(D2 0 ltac:(change(w2n(n2w 2:word 64))with 2;lia))as(p0&n0&Dz&L0&_&S0).
destruct(Yhl _ _ _ _ _ _ _ Body3)as(vs3&pc3&ls3&rt3&val3&z3&u3&Args3&Look3&Call3&Body4& ->).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ea in Args3;cbn in Args3;injection Args3 as<-.
assert(C2:code st2=Yi)by exact(proj1 M2).
unfold lookup_code in Look3;rewrite C2,Yad0 in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in Call3 end.
assert(Ar:Ya c3(strlit "arr")n1)by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ix:Ya c3(strlit "i")(n2w 0))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Wd:Ya c3(strlit "width")(n2w 20))by(unfold c3,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Dc:descriptor c3 n1(n2w 0)p0 n0)by exact Dz.
destruct(Yfj9 c3 z3 n1(n2w 0)p0 n0(n2w 20)(w2n payload+w2n size)val3 M2 Ar Ix Wd Dc S0 ltac:(lia)Call3)as(key& -> &K0&K20).
pose proof(YI _ _ _ _ Call3 M2)as M3.
lazymatch type of Body4 with evaluate(_,?st)=_=>set(st3:=st)in Body4 end.
destruct(Yhl _ _ _ _ _ _ _ Body4)as(vs4&pc4&ls4&rt4&val4&z4&u4&_&Look4&Call4&Body5& ->).
assert(M4:mapped z4).
{ rewrite(proj1 M3:code st3=Yi)in Look4;unfold lookup_code in Look4;destruct(FLOOKUP Yi _)as[[? [? ?]]|]in Look4;[|discriminate].
destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate];exact(YI _ _ _ _ Call4 M3). }
lazymatch type of Body5 with evaluate(_,?st)=_=>set(st4:=st)in Body5 end.
destruct(Yhl _ _ _ _ _ _ _ Body5)as(vs5&pc5&ls5&rt5&val5&z5&u5&_&Look5&Call5&Keys& ->).
assert(M5:mapped z5).
{ rewrite(proj1 M4:code st4=Yi)in Look5;unfold lookup_code in Look5;destruct(FLOOKUP Yi _)as[[? [? ?]]|]in Look5;[|discriminate].
destruct(_&&_)%bool in Look5;[injection Look5 as<- _ _|discriminate];exact(YI _ _ _ _ Call5 M4). }
lazymatch type of Keys with evaluate(_,?st)=_=>set(st5:=st)in Keys end.
assert(P5:Ya st5(strlit "recs")p)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(I5:Ya st5(strlit "i")i)by(unfold st5,st4,st3,st2,st1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I).
assert(A5:Ya st5(strlit "addr")key)by(unfold st5,st4,st3,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Yhl7 st5 u5 p i key M5 P5 I5 A5 Room Keys)as Wk.
change(w2n(n2w 20:word 64))with 20 in K20;exists key;split;[exact Wk|split;lia].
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
Import Qep QhO Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ Qfy Qaa QQ Qaj QhI.
Import Parameters SourceSemantics.
Import Qi2 QYB QdB Qad Qax ProtectedGlobal.
Import Q7U QWH Qa6 QnP Qa0a QxW QaWP Qas QcFu.
Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:Ysv s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 -> (forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->Ysv t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(YAB arr j 8)as(A0&A8).
assert(W0:w2n(Yn3 arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yo;lia).
assert(W8:w2n(Yn3 arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yo;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.
Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(YgW p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbBa p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.
Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YaH s hp fp sp ->YbA hp fp sp ->Ysv s arr(w2n cnt)lo hi ->hi<=w2n hp ->w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=YjW 16 ->w2n p+limit*24<=w2n hp ->w2n arr+w2n cnt*16<=w2n p -> (forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(YgW p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\ (forall j,j<w2n i ->memory t(YgW p(n2w j)24+n2w 0)%w=memory s(YgW p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:YjW 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yo;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(YhlB(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbBY(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")YGX eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))by(rewrite(QaO.Ybf(strlit "lst")YGX eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(YhZ(strlit "i")YGX 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(YgW p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbBa p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:Ysv u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbBS(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YI _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbBS(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.
Import QbXc Q52 QhP Qgv QfC Qaz QtE QbJ.
  Theorem YhlC {F} (s t:state 64 F)ret hp fp sp src len:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")src ->Ya s(strlit "len")len ->w2n src+w2n len<=w2n hp ->evaluate(YbB1,s)=(Some(panSem.Return ret),t) ->exists p count,ret=panSem.RStruct[ValWord p;ValWord count] /\ YgNo t p(w2n count)(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n len).
Proof.
intros M P0 O0 Ps Ls Lim E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&slices&mid&last&A&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ps,Ls;rewrite Ps,Ls in A;injection A as<-.
pose proof L as L';unfold lookup_code in L';rewrite(proj1 M),slices_lookup in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c0:=st)in Call end.
assert(Pc:Ya c0(strlit "p")src)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c0(strlit "len")len)by(unfold c0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ycls c0 mid hp fp sp src len slices M P0 O0 Pc Lc Lim Call)as(n' &Sl&D0).
destruct(YbBD c0 mid _ _ _ _ M P0 O0 Call)as(n& -> &Bnd&Start&At&Ord& (_&_&SlicesLow) &_).
injection Sl as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(C:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(args&pc' &ls' &sh&array&allocated&last' &Args&Look&Alloc&Tail& ->).
change(extra.OPT_MMAP(eval bound)[Panop Mul[YDT;panLang.Const(n2w 24)]]=Some args)in Args;cbn[extra.OPT_MMAP eval]in Args;destruct(eval bound YDT)as[[[count]| |]|]eqn:Cnt;try discriminate Args;injection Args as<-.
assert(Eq:eval bound YDT=Some(ValWord n))by(unfold bound,YDT;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Cnt in Eq;injection Eq as<-.
rewrite C in Look;set(p:=Yac hp(n2w(w2n count*16)))in*.
destruct(YAp _ _ _ _(dec_clock bound)allocated p fp sp array C At Ord Look Alloc)as(-> &Room&Ptr&Ok&AllocMem).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&end_& [= <-] &B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq access_loop YTM,entry)=(Some(panSem.Return ret),end_))in B.
assert(No:@YaMh F(fun _=>False)access_loop)by(intros st fin val Q;exact(YuF access_loop eq_refl _ _ _ Q)).
destruct(YdE access_loop YTM entry end_ ret No B)as(finish&Loop&Done).
assert(P:Ya entry(strlit "recs")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Lst:FLOOKUP(locals entry)(strlit "lst")=Some(panSem.RStruct[ValWord hp;ValWord count]))by(unfold entry,bound;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hp:heap_at entry(Yac p(count*n2w 24)%w))by(split;[apply Ptr|apply Ok]).
assert(MapB:mapped bound)by exact(YI _ c0 _ _ Call M).
assert(Map:mapped entry)by exact(YI _(set_locals ls'(dec_clock bound))_ _ Alloc MapB).
assert(Ne:eval entry YDT=Some(ValWord count))by(unfold YDT in*;unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt).
destruct(YbB0 entry finish _ _ _ Map P I Hp count Ne(N.le_0_l _)Loop)as(ws&q&Rows&_&_&Length).
assert(Size:w2n(count*n2w 24)%w=w2n count*24).
{ unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(w2n count*24<18446744073709551616);change(w2n count<=1944059872)in Bnd;lia. }
rewrite Size in Room.
assert(De:Ysv entry hp(w2n count)(w2n src)(w2n src+w2n len)).
{ unfold Ysv,descriptor in*;change(memory entry)with(memory allocated);rewrite AllocMem;exact D0. }
pose proof(w2n_lt(Yac p(count*n2w 24)%w))as Fit.
destruct(decoded_rows_keys _ _ _ _ _ Rows _ _ _ hp count(w2n src)(w2n src+w2n len)(w2n count)Map P I Lst Ptr Ok De ltac:(lia)ltac:(rewrite Length;cbn;lia)ltac:(lia)Bnd ltac:(lia)ltac:(lia))as(Keys&_).
assert(Mem:Yx end_=Yx finish).
{ rewrite evaluate_eqn in Done;cbn[YTM evaluate_body]in Done;destruct(eval finish _)in Done;[|discriminate Done];destruct(_<=? _)in Done;[injection Done as _<-;reflexivity|discriminate Done]. }
pose proof(Yuw _ _ _ _ Done)as V.
assert(Pf:Ya finish(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")access_loop eq_refl _ _ _ Loop Logic.I);exact P).
assert(Nf:eval finish YDT=Some(ValWord count)).
{ unfold YDT in*;cbn[eval]in Cnt|- *;rewrite(QaO.Ybf(strlit "lst")access_loop eq_refl _ _ _ Loop Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cnt. }
cbn[YTM eval extra.OPT_MMAP]in V;fold(eval finish YDT)in V;rewrite Pf,Nf in V;injection V as<-.
exists p,count;split;[reflexivity|].
change(w2n(n2w 0:word 64))with 0 in Keys,Length.
intros j J;destruct(Keys j ltac:(lia)ltac:(lia))as(k&W&K).
exists k;split;[|exact K].
change(memory end_(YgW p(n2w j)24)=panSem.Word k);rewrite(f_equal fst Mem:memory end_=memory finish).
rewrite<-(proj1 WORD_ADD_0(YgW p(n2w j)24));exact W.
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
Import Qam QN QT.
Open Scope N_scope.
Import Qep QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QaZ Qfy Qaa QQ Qc8 QhI QZ.
Import Parameters SourceSemantics.
Import QYB QdB Qax ProtectedGlobal.
Import Q7U QWH Qa6 QnP Q7E Qa0a QxW QbJN Qas QcFu.
Lemma descriptors_frame {F}(s t:state 64 F)arr cnt lo hi:Ysv s arr cnt lo hi ->w2n arr+cnt*16<dimword 64 -> (forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+cnt*16 ->memory t a=memory s a) ->Ysv t arr cnt lo hi.
Proof.
intros D Fit Keep j J;destruct(D j J)as(p0&n0& (Pd&Nd) &R);exists p0,n0;split;[|exact R].
destruct(YAB arr j 8)as(A0&A8).
assert(W0:w2n(Yn3 arr(n2w j))=w2n arr+j*16)by(rewrite A0;apply Yo;lia).
assert(W8:w2n(Yn3 arr(n2w j)+n2w 8)%w=w2n arr+(j*16+8))by(rewrite A8;apply Yo;lia).
split;[rewrite Keep by lia;exact Pd|rewrite Keep by lia;exact Nd].
Qed.
Lemma row_cell_number p j:w2n p+j*24+24<=dimword 64 ->w2n(YgW p(n2w j)24+n2w 0)%w=w2n p+j*24.
Proof.
intro Room;assert(Jw:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;lia).
pose proof(YbBa p(n2w j)0 ltac:(rewrite Jw;lia)ltac:(lia))as B;rewrite Jw in B;lia.
Qed.
Theorem decoded_rows_keys {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp arr cnt lo hi limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]) ->YaH s hp fp sp ->YbA hp fp sp ->Ysv s arr(w2n cnt)lo hi ->hi<=w2n hp ->w2n i+list.LENGTH ws<=limit ->limit<=w2n cnt ->limit<=YjW 16 ->w2n p+limit*24<=w2n hp ->w2n arr+w2n cnt*16<=w2n p -> (forall j,w2n i<=j ->j<w2n i+list.LENGTH ws ->exists k,memory t(YgW p(n2w j)24+n2w 0)%w=panSem.Word k/\lo<=w2n k/\w2n k+20<=hi) /\ (forall j,j<w2n i ->memory t(YgW p(n2w j)24+n2w 0)%w=memory s(YgW p(n2w j)24+n2w 0)%w).
Proof.
intro History;induction History;intros hp fp sp arr cnt lo hi limit M P I Lst Ptr O Desc Hi Size Lc Cap Region Below.
- split;[cbn[list.LENGTH];intros j A B;lia|reflexivity].
- cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Small:YjW 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yo;lia).
assert(RoomI:w2n p+w2n i*24+24<=dimword 64)by lia.
destruct(YhlB(dec_clock s)u hp fp sp p i arr cnt lo hi M Ptr O P I Lst Desc ltac:(lia)Hi RoomI H)as(key&Wk&Kl&Kh).
destruct(YbBY(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")YGX eq_refl _ _ _ H Logic.I);exact P).
assert(Lu:FLOOKUP(locals u)(strlit "lst")=Some(panSem.RStruct[ValWord arr;ValWord cnt]))by(rewrite(QaO.Ybf(strlit "lst")YGX eq_refl _ _ _ H Logic.I);exact Lst).
pose proof(YhZ(strlit "i")YGX 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
assert(Sep:forall cell,w2n cell<w2n p+w2n i*24 ->forall off,In off[0;8;16] ->cell<>(YgW p i 24+n2w off)%w).
{ intros cell L off Off Eq;assert(Sm:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbBa p i off RoomI Sm)as B;rewrite<-Eq in B;lia. }
assert(Du:Ysv u arr(w2n cnt)lo hi).
{ apply(descriptors_frame(dec_clock s)u arr(w2n cnt)lo hi Desc ltac:(lia)).
intros a A B;apply(YbBS(dec_clock s)u hp fp sp p i a M Ptr O P I);[apply Sep;lia|lia|exact H]. }
destruct(IHHistory next fp sp arr cnt lo hi limit(YI _(dec_clock s)_ _ H M)Pu Next Lu At Ord Du ltac:(lia)ltac:(lia)Lc Cap ltac:(lia)Below)as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+intros j A B;cbn[list.LENGTH]in B;destruct(N.eq_dec j(w2n i))as[->|Ne];[|apply Tail;lia].
pose proof(Earlier(w2n i)ltac:(lia))as Ei;rewrite n2w_w2n in Ei.
exists key;rewrite n2w_w2n,Ei;exact(conj Wk(conj Kl Kh)).
+intros j J;rewrite(Earlier j ltac:(lia)).
apply(YbBS(dec_clock s)u hp fp sp p i _ M Ptr O P I);[|rewrite row_cell_number by lia;lia|exact H].
apply Sep;rewrite row_cell_number by lia;lia.
Qed.
Import QbXc Qgv QfC QtE QbJ QcFv QbJN Q1s QbXl.
  Lemma YhlD {F}(s t:state 64 F)arr idx p n hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yh guestFn_tx_list_item,s)=(Some(panSem.Return ret),t) ->exists a m,ret=panSem.RStruct[ValWord a;ValWord m] /\w2n p<=w2n a/\w2n a+w2n m<=hi.
Proof.
intros M A I(P&N)Fit High Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One Yfj7]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One Yfj7))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(Yhi _ _ _ R)as(a& ->);destruct(Yhi _ _ _ S)as(b& ->).
pose proof(Ym0 _ _ _ _(Yvc s _ _ _ _ 16 A I)R)as W;change(memory s(Yn3 arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(Ym0 _ _ _ _(Yfj8 s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAp p n val hi(YaAo p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YNV _ _ _ _ _ _ _ Body)as(_&Done).
lazymatch type of Done with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yuw _ _ _ _ Done)as V;cbn[eval extra.OPT_MMAP]in V;rewrite It in V;cbn in V;injection V as<-.
exists addr,size;split;[reflexivity|split;lia].
Qed.
Lemma YhlE:FLOOKUP Yi(strlit "tx_list_item")=Some([(strlit "arr",One);(strlit "i",One)],(Yh guestFn_tx_list_item,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YhlF:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbB1,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
  Theorem YhlG {F}(s t:state 64 F)hp fp sp tx arr kk cnt lo hi:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->Ya s(strlit "arr")arr ->Ya s(strlit "k")kk ->Ysv s arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->evaluate(YbC8,s)=(None,t) ->exists p count,Yj t tx 208=panSem.Word p/\Yj t tx 216=panSem.Word count/\ YgNo t p(w2n count)(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M Ptr O Tx Before A K Desc Kc Hi E.
pose proof(w2n_lt hp)as Hfit.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&Args&L&Call&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,K;rewrite A,K in Args;injection Args as<-.
rewrite(proj1 M)in L;pose proof L as L';unfold lookup_code in L';rewrite YhlE in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Call with evaluate(_,?st)=_=>set(c1:=st)in Call end.
assert(Ac:Ya c1(strlit "arr")arr)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ic:Ya c1(strlit "i")kk)by(unfold c1,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Desc(w2n kk)Kc)as(p0&n0&Dd&L0&_&S0);rewrite n2w_w2n in Dd.
destruct(YhlD c1 mid arr kk p0 n0 hi ret M Ac Ic Dd S0 ltac:(lia)Call)as(a&m& -> &Pa&Am).
assert(Low0:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbBP(strlit "tx_list_item")_ _ _ _ c1 mid _(n2w 0)ltac:(vm_compute;reflexivity)L M Call _ _ _ Ptr O Low0)as(n1&P1&O1&G1&_).
pose proof(YI _ _ _ _ Call M)as M1.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in Body end.
destruct(Yhl _ _ _ _ _ _ _ Body)as(vs2&pc2&ls2&sh2&ret2&mid2&last2&Args2&L2&Call2&Body2& ->).
assert(Al:FLOOKUP(locals bound)(strlit "al")=Some(panSem.RStruct[ValWord a;ValWord m]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Al in Args2;cbn in Args2;injection Args2 as<-.
rewrite(proj1 M1:code bound=Yi)in L2;pose proof L2 as L2';unfold lookup_code in L2';rewrite YhlF in L2';destruct(_&&_)%bool in L2';[injection L2' as<- <- <-|discriminate L2'].
lazymatch type of Call2 with evaluate(_,?st)=_=>set(c2:=st)in Call2 end.
assert(Pc:Ya c2(strlit "p")a)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Lc:Ya c2(strlit "len")m)by(unfold c2,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YhlC c2 mid2 ret2 n1 fp sp a m M1 P1 O1 Pc Lc ltac:(lia)Call2)as(p&count& -> &Keys).
destruct(YbBq c2 mid2 _ n1 fp sp M1 P1 O1 Call2)as(p' &count' &ws&Eq&_&_&_& (next&_&_& (Hp1&_) &Rows)).
injection Eq as<- <-.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(bound2:=st)in Body2 end.
assert(Tb:Ya bound2(strlit "tx")tx)by(unfold bound2,bound,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound2)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord count]))by(unfold bound2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCB bound2 last2 tx p count Tb Pair Body2)as(Base&Count&_&Clean).
exists p,count;split;[exact Base|split;[exact Count|]].
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|lia].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Rows _ Jw)as(Rl&Rh).
pose proof(YgOJ p(n2w j)ltac:(pose proof(proj1 O1)as H;unfold sourceBase in H;lia))as RS.
assert(T208:w2n(tx+n2w 208)%w=w2n tx+208)by(apply Yo;lia).
assert(T216:w2n(tx+n2w 216)%w=w2n tx+216)by(apply Yo;lia).
change(memory last2(YgW p(n2w j)24)=panSem.Word k).
rewrite Clean;[exact W|intro X;rewrite X in RS;lia|intro X;rewrite X in RS;lia].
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaZ QaD Qaa QQ QZ.
Import Parameters SourceSemantics.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ Q9j Q1s.
Import QqB Qbb ProtectedGlobal QaO QU.
Import QZ9 Q9z QaXV QaXU QaXW QbXm QcFw QbXl QxW.
  Lemma YhlH {F}(post last:state 64 F)ret tx tag next fp sp cell:mapped post ->Ya post(strlit "tx")tx ->Ya post(strlit "t")tag ->YaH post next fp sp ->YbA next fp sp ->w2n cell+8<=w2n next ->(forall d,224<=d<384 ->cell<>(tx+n2w d)%w) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->memory last cell=memory post cell.
Proof.
intros M Tx Tag Ptr O Low Out Run.
rewrite following_access in Run;destruct(YaE YP1 _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(Tb:Ya b(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YP1 eq_refl _ _ _ Blob Logic.I);exact Tx).
assert(Tagb:Ya b(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YP1 eq_refl _ _ _ Blob Logic.I);exact Tag).
assert(Kb:exists q,YaH b q fp sp/\YbA q fp sp/\w2n next<=w2n q/\memory b cell=memory post cell).
{ destruct(classical_dec(tag=n2w 3))as[->|Other].
- exact(YcpT post b cell tx M Tx Tag ltac:(intros d D;apply Out;lia)Blob next fp sp Ptr O Low).
- assert(SkipB:evaluate(YP1,post)=(None,post))by(apply(YcpQ post tag(n2w 3));assumption);rewrite SkipB in Blob;injection Blob as<-.
exists next;split;[exact Ptr|split;[exact O|split;[lia|reflexivity]]]. }
destruct Kb as(q&Q&Oq&Gq&Mb).
pose proof(YI _ _ _ _ Blob M)as Mb'.
destruct(YaE YXp _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YXp eq_refl _ _ _ Auth Logic.I);exact Tb).
assert(Mz:memory z cell=memory b cell).
{ destruct(classical_dec(tag=n2w 4))as[->|Other].
- destruct(YbCU b z cell tx Mb' Tb Tagb ltac:(apply Out;lia)ltac:(apply Out;lia)Auth q fp sp Q Oq ltac:(lia))as(_&_&_&_&E);exact E.
- assert(SkipA:evaluate(YXp,b)=(None,b))by(apply(YcpQ b tag(n2w 4));assumption);rewrite SkipA in Auth;injection Auth as<-;reflexivity. }
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mb'))as Cz.
destruct(YbC3 z last tx ret cell ltac:(intros d D;apply Out;lia)Cz Tz Done)as(_&Ml).
rewrite Ml,Mz,Mb;reflexivity.
Qed.
  Theorem YhlI {F}(pre post last:state 64 F)ret hp fp sp tx tag arr kk cnt lo hi:mapped pre ->YaH pre hp fp sp ->YbA hp fp sp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->w2n tx+400<=w2n hp ->Ya pre(strlit "arr")arr ->Ya pre(strlit "k")kk ->Ysv pre arr cnt lo hi ->w2n kk<cnt ->hi<=w2n hp ->evaluate(YEo,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return ret),last) ->ret=ValWord tx/\YgOL last tx(fun k=>lo<=w2n k/\w2n k+20<=hi).
Proof.
intros M P O Tx Tag Typed Size A K Desc Kc Hi Arm Run.
destruct(YcpX pre post last ret hp fp sp tx tag M P O Tx Tag Typed Size Arm Run)as(Val&Widths).
split;[exact Val|split;[exact Widths|]].
pose proof(YcpP _ _ _ _ _ _ _ M P O Tx Tag Typed Size Arm)as Table.
pose proof Arm as Arm';unfold YEo in Arm';rewrite evaluate_eqn in Arm';cbn[evaluate_body eval]in Arm';rewrite Tag in Arm'.
cbn[ValWord asm.word_cmp]in Arm';rewrite(bool_decide_eq_false_2 _ Typed)in Arm'.
change(evaluate(YbC8,pre)=(None,post))in Arm'.
destruct(YhlG pre post hp fp sp tx arr kk cnt lo hi M P O Tx Size A K Desc Kc Hi Arm')as(p&count&B&C&Keys).
destruct Table as(p0&n0&ws0&B0&N0&_&_&_& (next&Ptr&Ord& (Start&Pn) &Region)).
rewrite B in B0;injection B0 as<-;rewrite C in N0;injection N0 as<-.
pose proof(YI _ _ _ _ Arm M)as Mp.
assert(Tp:Ya post(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YEo eq_refl _ _ _ Arm Logic.I);exact Tx).
assert(Tagp:Ya post(strlit "t")tag)by(unfold Ya;rewrite(QaO.Ybf(strlit "t")YEo eq_refl _ _ _ Arm Logic.I);exact Tag).
pose proof(w2n_lt next)as Nfit;pose proof(w2n_lt hp)as Hfit.
assert(Keep:forall cell,w2n tx+384<=w2n cell ->w2n cell+8<=w2n next ->memory last cell=memory post cell).
{ intros cell L1 L2;apply(YhlH post last ret tx tag next fp sp cell Mp Tp Tagp Ptr Ord L2);[|exact Run].
intros d D Eq;rewrite Eq in L1;rewrite Yo in L1 by lia;lia. }
assert(Hd:forall d,d=208 \/d=216 ->Yj last tx d=Yj post tx d).
{ intros d D;unfold Yj;assert(Dd:d<224)by lia.
apply(YhlH post last ret tx tag next fp sp _ Mp Tp Tagp Ptr Ord);[rewrite Yo by lia;lia| |exact Run].
intros d' D' Eq;assert(X:w2n(tx+n2w d)%w=w2n(tx+n2w d')%w)by(rewrite Eq;reflexivity).
rewrite !Yo in X by lia;lia. }
intros p' n' Bp Bn;rewrite Hd in Bp,Bn by auto;rewrite B in Bp;injection Bp as<-;rewrite C in Bn;injection Bn as<-.
intros j J;destruct(Keys j J)as(k&W&Kb);exists k;split;[|exact Kb].
assert(Jw:w2n(n2w j:word 64)<w2n count)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt count);lia]).
destruct(Region _ Jw)as(Rl&Rh).
pose proof(YgOJ p(n2w j)ltac:(pose proof(proj1 O)as H;unfold sourceBase in H;lia))as RS.
rewrite Keep by lia;exact W.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaD QQ QZ.
Import Parameters SourceSemantics.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ Q9j Q1s.
Import QqB Qbb ProtectedGlobal QU.
Import QZ9 Q9z QaXU.
Import QbXm QaX.
Local Opaque Yi.
Theorem YhlJ {F}(pre post last:state 64 F)rv tx hp fp sp(P:word 64->Prop):mapped pre ->YaH pre hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->Ya pre(strlit "tx")tx ->Ya pre(strlit "t")(n2w 0) ->Yj pre tx 208=panSem.Word(n2w 0) ->Yj pre tx 216=panSem.Word(n2w 0) ->evaluate(YEo,pre)=(None,post) ->evaluate(after_access,post)=(Some(panSem.Return rv),last) ->rv=ValWord tx/\YgOL last tx P.
Proof.
intros M A O Room Tx Tag Base Count Arm Run.
assert(Skip:evaluate(YEo,pre)=(None,pre)).
{ unfold YEo;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite Tag.
change(evaluate(panLang.Skip,pre)=(None,pre));rewrite evaluate_eqn;reflexivity. }
rewrite Skip in Arm;injection Arm as<-;rewrite following_access in Run.
destruct(YaE YP1 _ _ _ _ eq_refl Run)as(b&Blob&Tail).
assert(S3:evaluate(YP1,pre)=(None,pre))by(apply(YcpQ pre(n2w 0)(n2w 3));[exact Tag|discriminate]);rewrite S3 in Blob;injection Blob as<-.
destruct(YaE YXp _ _ _ _ eq_refl Tail)as(z&Auth&Done).
assert(S4:evaluate(YXp,pre)=(None,pre))by(apply(YcpQ pre(n2w 0)(n2w 4));[exact Tag|discriminate]);rewrite S4 in Auth;injection Auth as<-.
assert(Keep:forall k,k<288 ->rv=ValWord tx/\Yj last tx k=Yj pre tx k).
{ intros k K;refine(YbC3 pre last tx rv(tx+n2w k)%w _(proj1 M)Tx Done).
Unshelve. intros d D E;apply(proj1(Ydy tx k d ltac:(change(k<18446744073709551616);lia)ltac:(change(d<18446744073709551616);lia)))in E;lia. }
destruct(Keep 208 ltac:(lia))as(R&B);destruct(Keep 216 ltac:(lia))as(_&Nn);rewrite Base in B;rewrite Count in Nn.
split;[exact R|split].
- exists(n2w 0),(n2w 0),[];split;[exact B|split;[exact Nn|split;[reflexivity|split;[exact(N.le_0_l _)|split;[exact Logic.I|]]]]].
split;[|intros j J;change(w2n j<0)in J;lia].
exists hp,fp,sp;split;[unfold YaH;rewrite(YbCX _ _ _ _(proj1 M)Tx Done);exact A|].
split;[exact O|split;[exact Room|intros j J;change(w2n j<0)in J;lia]].
- intros p n _ C;rewrite Nn in C;injection C as<-;intros j J;change(j<0)in J;lia.
Qed.
End QcFy.
Module QcFz.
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
Import QU QaN Qa4 QJ.
Local Opaque evaluate Yi.
Import QaB QaZ QaD Qaa QQ Qfv Qaj Qba QZ.
Import Parameters SourceSemantics.
Import Qad ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ Q9j Q1s Qmr QxW Qb3d Q1B QcFt Qb3e QcFv QcFx QbXm QcFw Qro Qcz QaXX.
Example after_slices_shape:exists sh er ea rest2,YKq=Dec(strlit "arr")sh(RField 0(Var Local(strlit "lst"))) (Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2) /\ spine_framed(strlit "arr")YbC9(Seq(If(Cmp asm.NotEqual(RField 1(Var Local(strlit "lst")))(Var Local(strlit "nfields")))(Raise er ea)panLang.Skip)rest2)=true.
Proof. do 4 eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example k_range:pvrange(strlit "k")YbC9 YKq 0 18446744073709551615=Some(6,8).
Proof. vm_compute;reflexivity. Qed.
Example after_slices_keys:prefix_target YbC9[strlit "tx"]YKq=Some(Seq YEo after_access).
Proof. reflexivity. Qed.
Example decoder_small:decls_good small YzL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhlK {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst;reflexivity.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
  Lemma YhlL {F}(pre post:state 64 F)tag:mapped pre ->Ya pre(strlit "t")tag ->tag<>n2w 0 ->evaluate(YEo,pre)=(None,post) ->exists kk,Ya pre(strlit "k")kk.
Proof.
intros M Tag Nz Arm;unfold YEo in Arm;rewrite evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite Tag in Arm.
cbn[ValWord asm.word_cmp]in Arm;rewrite(bool_decide_eq_false_2 _ Nz)in Arm.
change(evaluate(YbC8,pre)=(None,post))in Arm.
destruct(Yhl _ _ _ _ _ _ _ Arm)as(vs&pc&ls&sh&ret&mid&last&Args&L&_).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals pre)(strlit "arr"))as[va|];[|discriminate Args].
destruct(FLOOKUP(locals pre)(strlit "k"))as[vk|]eqn:K;[|discriminate Args];injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),YhlE in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_&B);apply bool_decide_spec in B.
inversion B as[|? ? ? ? _ R1];subst;inversion R1 as[|? ? ? ? Sk _];subst.
cbn in Sk;destruct(YfC vk(eq_sym Sk))as(kk& ->);exists kk;exact K.
Qed.
  Import QcFy QbJa.
Theorem YhlM {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaH s hp0 fp0 sp0 ->YbA hp0 fp0 sp0 ->YsZ small s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(YzL,s)=(Some(panSem.Return rv),t) ->exists(pre post last:state 64 F)tx hp fp sp,(forall off,off=208 \/off=216 ->Yj pre tx off=panSem.Word(n2w 0)) /\reached YzL s YEo pre/\mapped pre/\ Ya pre(strlit "tx")tx/\YaH pre hp fp sp/\YbA hp fp sp/\w2n tx+400<=w2n hp/\ evaluate(YEo,pre)=(None,post) /\evaluate(after_access,post)=(Some(panSem.Return rv),last) /\ Yx t=Yx last/\ exists arr(cnt:word 64),Ya pre(strlit "arr")arr/\Ysv pre arr(w2n cnt)(w2n src)(w2n src+w2n n) /\ w2n src+w2n n<=w2n hp/\9<=w2n cnt/\(forall kk,Ya pre(strlit "k")kk ->w2n kk<w2n cnt).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(Yhl4 s t rv hp0 fp0 sp0 src n M P0 O0 Ps Ls Room E)as(second&last&tx&h&cnt&fp&sp&Zero&R3&Body&Mem&M2&Tx&TxRoom&Lst&D&SrcH&P2&O2&SliceRoom&NF).
set(hp:=Yac h(n2w(w2n cnt*16)))in*.
pose proof(w2n_lt hp)as Hfit.
destruct(Yg9 _ _ _ _ after_slices_keys _ _ _ _ _ R3 Body)as(pre&last' &Path3&R&Slots3&End).
destruct(YcM8 small Yemz YzL s YKq second(proj1 M)decoder_small W0 R3)as(W2&_).
destruct(YfM _ _ _ _ _ Path3)as(z&Run&Same).
destruct(YenD second z tx hp fp sp M2 W2 P2 O2 Tx ltac:(lia)Run)as(Pz&Keep).
assert(Pp:YaH pre hp fp sp)by(unfold YaH in*;rewrite<-(f_equal snd Same:globals z=globals pre);exact Pz).
assert(Kp:forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory second a)by(intros a L1 L2;rewrite<-(f_equal fst Same:memory z=memory pre);exact(Keep a L1 L2)).
assert(Mp:mapped pre)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(Tp:Ya pre(strlit "tx")tx)by(unfold Ya;rewrite(Slots3 _(or_introl eq_refl));exact Tx).
  destruct after_slices_shape as(sh&er&ea&rest2&Sh&Fa).
pose proof Path3 as Q;rewrite Sh in Q.
destruct(path_dec _ _ _ _ _ _ _ _ Q eq_refl)as(va&Eva&Q1).
cbn[eval]in Eva;rewrite Lst in Eva;cbn in Eva;injection Eva as<-.
pose proof(YfXB _ _ _ _ _ _ Q1 Fa)as Ap.
assert(Arr:Ya pre(strlit "arr")h)by(unfold Ya;rewrite Ap;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(path_seq _ _ _ _ _ _ Q1 eq_refl)as(x2&G&_).
pose proof(YhlK _ _ _ _ _ G)as G0.
cbn[eval]in G0;cbn[set_var set_locals locals]in G0;rewrite !FLOOKUP_UPDATE in G0;cbn in G0;rewrite Lst in G0;cbn in G0.
destruct(FLOOKUP(locals second)(strlit "nfields"))as[[[nf]| |]|]eqn:Nf in G0;try discriminate G0.
cbn[ValWord asm.word_cmp]in G0.
assert(Cn:cnt=nf).
{ destruct(decide(cnt=nf))as[Eq|Ne];[exact Eq|].
change(Some(ValWord(if negb(bool_decide(cnt=nf))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G0.
destruct(bool_decide(cnt=nf))eqn:Z in G0;[apply bool_decide_spec in Z;contradiction|injection G0 as G0;vm_compute in G0;discriminate G0]. }
subst nf;pose proof(NF cnt Nf)as Cr.
pose proof(YfXA(strlit "k")_ _ _ _ _ Path3 0 18446744073709551615 6 8 k_range ltac:(intros w _;pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia))as Kr.
  assert(Dp:Ysv pre h(w2n cnt)(w2n src)(w2n src+w2n n)).
{ apply(descriptors_frame second pre h(w2n cnt)_ _ D ltac:(lia)).
intros a A1 A2;apply Kp;lia. }
destruct(Ysm _ _ _ _ _ Path3 _ _ End)as(e3&E3&MG3);rewrite Body in E3;injection E3 as<-.
destruct(YaE YEo after_access pre last' rv eq_refl End)as(post&Arm&Rest).
exists pre,post,last',tx,hp,fp,sp;split.
{ intros off Qoff;unfold Yj;rewrite<-(f_equal fst Same:memory z=memory pre).
destruct(YfjZ second z tx hp fp sp M2 P2 O2 Tx ltac:(intros xx shape0 Bad;discriminate)ltac:(lia)Run)as(_&W).
rewrite(W(tx+n2w off)%w);[exact(Zero off Qoff)| |];rewrite Yo by lia;lia. }
split;[eapply reached_child;[exact R|apply seq_left_run]|].
split;[exact Mp|split;[exact Tp|split;[exact Pp|split;[exact O2|split;[lia|split;[exact Arm|split;[exact Rest|split;[exact(eq_trans Mem MG3)|]]]]]]]].
exists h,cnt;split;[exact Arr|split;[exact Dp|split;[lia|split;[lia|]]]].
intros kk K;pose proof(Kr kk K);lia.
Qed.
  Theorem YhlN {F}(s t:state 64 F)rv hp0 fp0 sp0 src n:mapped s ->YaH s hp0 fp0 sp0 ->YbA hp0 fp0 sp0 ->YsZ small s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->w2n src+w2n n<=w2n hp0 ->evaluate(YzL,s)=(Some(panSem.Return rv),t) ->exists tx,rv=ValWord tx/\YgOL t tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n).
Proof.
intros M P0 O0 W0 Ps Ls Room E.
destruct(YhlM s t rv hp0 fp0 sp0 src n M P0 O0 W0 Ps Ls Room E)as(pre&post&last&tx&hp&fp&sp&Zero&R&Mp&Tx&P&O&Before&Arm&Tail&Mem&arr&cnt&Ar&D&Hi&_&Kc).
destruct(YcpY _ _ Arm)as(tag&Tag);exists tx.
assert(K:rv=ValWord tx/\YgOL last tx(fun k=>w2n src<=w2n k/\w2n k+20<=w2n src+w2n n)).
{ destruct(classical_dec(tag=n2w 0))as[->|Nonzero].
- exact(YhlJ pre post last rv tx hp fp sp _ Mp P O Before Tx Tag(Zero 208(or_introl eq_refl))(Zero 216(or_intror eq_refl))Arm Tail).
- destruct(YhlL pre post tag Mp Tag Nonzero Arm)as(kk&Id).
exact(YhlI pre post last rv hp fp sp tx tag arr kk(w2n cnt)(w2n src)(w2n src+w2n n)Mp P O Tx Tag Nonzero Before Ar Id D(Kc kk Id)Hi Arm Tail). }
split;[exact(proj1 K)|exact(YgON _ _ _ _ Mem(proj2 K))].
Qed.
End QcFz.
Module QcG0.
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
Import Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ Q9j Qmr Q1B Qb3e Qro QbX.
  Theorem YhlO {F}(s t:state 64 F)rv src n:mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->evaluate(Ym3,s)=(Some(panSem.Return rv),t) ->exists(entry finish:state 64 F),evaluate(YzL,entry)=(Some(panSem.Return rv),finish) /\ mapped entry/\Yx entry=Yx s/\Yx t=Yx finish/\ Ya entry(strlit "p")src/\Ya entry(strlit "len")n/\YsZ small entry.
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
assert(Fn:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YzL,One)))by(vm_compute;reflexivity).
pose proof L as L';unfold lookup_code in L';rewrite C,Fn in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
pose proof(YcM5 small Yemz caller _ _ _ _ _ C L)as(Gl&_).
assert(Av:vs=[ValWord src;ValWord n]).
{ cbn[OPT_MMAP eval]in Args;unfold caller,Ya in*;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Ps,Ls in Args;injection Args as<-;reflexivity. }
subst vs.
destruct(evaluate(YzL,set_locals _(dec_clock caller)))as[[res|]child]eqn:Call;[destruct res|];try discriminate T.
- destruct(negb _)in T;[discriminate T|];destruct(is_valid_value _ _ _ _)in T;[|discriminate T].
rewrite evaluate_eqn in T;cbn[evaluate_body eval set_kvar set_var set_locals locals]in T;rewrite FLOOKUP_UPDATE in T;destruct(decide(strlit "tx"=strlit "tx"));[|congruence].
destruct(_<=? _)in T;[injection T as<- <-|discriminate T].
eexists _,child;split;[exact Call|split;[exact M|split;[reflexivity|split;[reflexivity|]]]].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|].
split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Gl].
- destruct(bool_decide _)in T;[destruct(FLOOKUP _ _)in T|];try discriminate T;destruct(_&&_)%bool in T;[|discriminate T].
rewrite(evaluate_eqn(Raise _ _))in T;cbn[evaluate_body]in T;destruct(FLOOKUP _ _)in T;[|discriminate T];destruct(eval _ _)in T;[|discriminate T];destruct(_&&_)%bool in T;discriminate T.
Qed.
    End QcG0.
Module QcG1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae QN QT QU QQ Qac QG QJ Qak Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX Qmr QaX.
Import extra.
Import asm.
Import lemmas.
Import QaJ QcFk QVe QcFo Qan.
Import QcFp QcFl QcFj QcG0 QcFz QbXm QQK Qaj Qpb Qcb QDM Qbj.
Theorem YhlP {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yag en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->Ya en(strlit "tx")tx -> (exists iter,reached QG.entry_call start YdM iter/\lower<=clock iter/\ forall bo arr pl rows n bs c,YbR iter bo arr pl rows n bs c ->YuI en bs(Yei5 tx)) /\ YgOL en tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx).
Proof.
intros M R Cut Input Name.
destruct(Ycoj start en M R)as(u&At&Edge&G&Mem&Dom&I).
destruct(Yhkp start u M At)as(iter&ls&rv&last&Site&Path&Enter&Run&Tx&Gu&Mu&_).
assert(Time:lower<=clock iter)by(pose proof(Yay _ _ _ _ Path);pose proof(YBs _ _ _ _ Edge);lia).
pose proof(Input iter Time Site)as Bd;pose proof Bd as(arr&n&j&pl&hp&Arr&Id&J&Rows& (old&fp&sp&Ap&O) &H&Fit).
pose proof(proj1 Ap)as Hp;unfold Yn in H;rewrite Hp in H;injection H as<-.
pose proof(path_mapped _ _ _ _ M Site)as Mi.
destruct Enter as(vs&Args&Look&Tick);destruct(Yhko iter arr n j pl vs Arr Id J Rows Args)as(src&len& -> &End).
pose proof(Yhkv iter src len Bd Args)as Floor.
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Ym3,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mi)in Look.
destruct(QcFj.Yhki(dec_clock iter)_ _ _ _ _ src len Fn Look)as(Ps&Ls).
destruct(YhlO(set_locals ls(dec_clock iter))last rv src len Mi Ps Ls Run)as(rlp&finish&Dec&Mr&MG0&MG1&P&L&Good).
assert(A:YaH rlp old fp sp)by(unfold YaH;rewrite(f_equal snd MG0:globals rlp=globals iter);exact Ap).
destruct(YhlN rlp finish rv old fp sp src len Mr A O Good P L ltac:(lia)Dec)as(out& -> &K).
pose proof(Yhku u en out(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Etx.
unfold Ya in Name,Etx;rewrite Etx in Name;injection Name as<-.
assert(EndMG:Yx en=Yx last)by(unfold Yx;rewrite G,Mem,Gu,Mu;reflexivity).
destruct(YgON finish en out _(eq_trans EndMG MG1)K)as(Widths&Keys).
assert(Ar:Y7(set_locals ls(dec_clock iter)))by(exists old,fp,sp;exact(conj Ap O)).
destruct(Yhkl(set_locals ls(dec_clock iter))last(ValWord out)src len old Mi Ar Ps Ls(proj1 Ap)ltac:(lia)Run)as(_&Eq&_);injection Eq as ->.
split.
{ exists iter;split;[exact Site|split;[exact Time|]];intros bo array payload rows count bs c Catalog.
apply(Yei6 iter en bs payload rows count bo array c old Catalog(proj1 Ap)).
- rewrite(proj2(path_mapped _ _ _ _ M R)),(proj2 Mi);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros a Lo Hi;rewrite Mem,Mu.
destruct(Ycpo(set_locals ls(dec_clock iter))last old fp sp(ValWord old)a Mi Ap O Hi Run)as(next&_&_&_&Keep);exact Keep. }
split;[exact Widths|intros p count Pn Cn i Bound].
destruct(Keys p count Pn Cn i Bound)as(key&Word&Bnd);exists key;split;[exact Word|split;lia].
Qed.
End QcG1.
Module QcG2.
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
Import QbX QaX.
Import extra.
Import asm.
Import lemmas.
Import Qan.
Import QbXm QQK Qpb Qcb QcG1.
Theorem YhlQ {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yag en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->Ya en(strlit "tx")tx -> (exists iter,reached QG.entry_call start YdM iter/\lower<=clock iter/\ forall bo arr pl rows n bs c,YbR iter bo arr pl rows n bs c ->YuI en bs(Yei5 tx)) /\ YgOL en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name.
destruct(YhlP start en lower tx M R Cut Input Name)as(Origin&Width&Keys).
split;[exact Origin|split;[exact Width|]];intros p n Pn Cn j Bound.
destruct(Keys p n Pn Cn j Bound)as(key&Word&Low&High);exists key;auto.
Qed.
Theorem YhlR {F}(start en:state 64 F)lower tx:mapped start ->reached QG.entry_call start Yag en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->Ya en(strlit "tx")tx ->YgOL en tx(fun key=>w2n YG<=w2n key).
Proof.
intros M R Cut Input Name;exact(proj2(YhlQ start en lower tx M R Cut Input Name)).
Qed.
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
Import QH9 Qdr Qai QQ QG QN QJ Qae QaT Qau Qar Qat Qck Qab QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaN ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Qcb Qc0 Qlj Qpb.
Definition YhlS(base top b:word 64)(bytes:N):=b=base/\bytes=w2n top-w2n base.
Theorem YhlT {F}(start pre m:state 64 F)lower bs pl rows n bo arr c base tx log buf:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc0.fresh_tx_call pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->YbR pre bo arr pl rows n bs c ->YuI pre bs(Yei5 base) ->88<=w2n base ->(forall hp,Yn pre hp ->w2n base+400<=w2n hp) ->Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YcH bs pl rows n bo arr tx log buf(YhlS base tx)m.
Proof.
intros M B U P Cut At Run C Sep Floor Room Group.
destruct(Yei1 start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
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
End QcG3.
Module QcG4.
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
Import QbX QaX QVQ QaR Qab Qai Qw9 QiG.
Import alignment.
Import QoT QQK QcFq QcFr QcG2 QcG3 Qc0 QH9 Qck Qat.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Ygp first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Theorem YhlU en m decoded ts log buf: (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->lower<=clock en ->Ya en(strlit "tx")decoded ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->Ya2 m bs pl rows n bo arr ts log(BuilderKeyBuffer buf) ->YcH bs pl rows n bo arr ts log buf(YhlS decoded ts)m.
Proof.
intros Input At Cut Name Fresh Group.
destruct(Yhkz start first lower bo arr pl rows n bs ws M B U P Seed Body en At Cut Input)as(obj&key&End& (Tx&Cell&K&Floor&h&fp&sp&Ap&Ord&Room) &_).
unfold Ya in Name,Tx;rewrite Name in Tx;injection Tx as<-.
destruct(YhlQ start en lower decoded M At Cut Input Name)as((it&Seen&Time&Blocks) &_).
destruct(Yhky start first lower bo arr pl rows n bs ws M B U P Seed Body it Seen Time)as(_& [_ Catalog] &_).
destruct(YevM start first lower bo arr pl rows n bs ws en M B U P Seed Body At Cut)as(_& [_ Current] &_).
assert(Site:reached QG.entry_call start Qc0.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
apply(YhlT start en m lower bs pl rows n bo arr ws decoded ts log buf M B U P Cut Site Fresh(Current ws eq_refl) (Blocks bo arr pl rows n bs ws(Catalog ws eq_refl))).
- change(2701132496<=w2n decoded)in Floor;lia.
- intros hp H;unfold Yn in H;rewrite(proj1 Ap)in H;injection H as<-;exact Room.
- exact Group.
Qed.
End Guarded.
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
Import QH9 Qdr QN QJ Qcy QaT Qau Qat Qck Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaN ProtectedGlobal Qak QD1.
Import QSG Qg2.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Qlj Q0d.
Lemma YhlV {F}(s:state 64 F)bs pl rows n bo arr tx log builder:Ya2 s bs pl rows n bo arr tx log builder ->YHD s bs pl rows n bo arr tx log builder ->Ypz s bs bo arr.
Proof.
intros(top&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&ND&Gr&Range)Sep h items Bind Ready.
assert(Eq:items=old).
{ apply(Yvp s h top bs _ items old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst items;intros item I b len Seg;exact(Sep top old fresh Bl Tr Gr item(in_or_app _ _ _(or_introl I))b len Seg).
Qed.
Definition YhlW(extra:word 64->N->Prop) (bo arr b:word 64)(len:N):=extra b len \/ (b=bo/\len=Ydk bo arr).
Lemma YhlX {F}(s:state 64 F)bs pl rows n bo arr tx log buf extra:YcH bs pl rows n bo arr tx log buf extra s ->w2n bo<=w2n arr ->YHD s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YcH bs pl rows n bo arr tx log buf(YhlW extra bo arr)s.
Proof.
intros(G&Bounds&Apart)Order Gap.
destruct(receipt_gap_layout s bs pl rows n bo arr tx log buf G Order Gap)as(_&Fits&Sep).
split;[exact G|split].
- intros h H b len[I|I];[exact(Bounds h H b len I)|exact(Fits h H b len I)].
- intros h old fresh H Bl Tr Gr item I b len c k[Q|Q]Seg; [exact(Apart h old fresh H Bl Tr Gr item I b len c k Q Seg)|exact(Sep h old fresh H Bl Tr Gr item I b len c k Q Seg)].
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
Import QH9 Qdr QN QJ QaT Qau Qat Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaN ProtectedGlobal Qak QD1.
Local Abbreviation mark:=(Yfu "sender").
Import Q8x Q8y QHG QiG Q0d Q5N.
Local Abbreviation price:= (Yfu "price").
Import Q69 QcG3 Qlj QbX.
Definition YhlY bs pl rows n bo arr ts log buf decoded b len:=YpB bs pl rows n bo arr ts log buf b len \/YhlS decoded ts b len.
Lemma YhlZ {F}(s:state 64 F)bs pl rows n bo arr ts log buf decoded:YcH bs pl rows n bo arr ts log buf(YhlS decoded ts)s ->YcH bs pl rows n bo arr ts log buf(YhlY bs pl rows n bo arr ts log buf decoded)s.
Proof.
intros(G&Range&Sep).
destruct(YekO s bs pl rows n bo arr ts log buf G)as(_&RangeH&SepH).
split;[exact G|split].
- intros h H b len[I|I];[exact(RangeH h H b len I)|exact(Range h H b len I)].
- intros h os fs H Bl Tr Gr item I b len x k[A|A]; [exact(SepH h os fs H Bl Tr Gr item I b len x k A)|exact(Sep h os fs H Bl Tr Gr item I b len x k A)].
Qed.
Import Q8z QcG5.
Definition Yhla bs pl rows n bo arr ts log buf decoded:=YhlW(YhlY bs pl rows n bo arr ts log buf decoded)bo arr.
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
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ QY QaT Qau Qar Qay Qat Qab QU QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ QTL.
Import QaN ProtectedGlobal Qak QD1.
Import Qku QHG QiG Q5N.
Import extra.
Import SiteTracker QbJ Qb7.
Import QIY Qb32 Qb35 QbXt QVl QcEz QcFd QcG6 QcEs.
Theorem Yhlb input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key decoded storage:let reg:=Ynn(Yhla bs pl rows n bo arr ts log buf decoded)key in let small:=Ynn(YpB bs pl rows n bo arr ts log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 p ->caller_path YeU Yee e Yf1 p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=w2n decoded ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key ->query_owned reg key ->YcH bs pl rows n bo arr ts log buf reg p ->query_owned small key ->YcH bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->Yif ts storage p ->YcH bs pl rows n bo arr ts log buf reg e/\ forall b len a,reg b len ->YA b len a ->w2n bo<=w2n a ->w2n(YD bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros reg small D start U P Out Site Path Cut Bo J SB Bs Arr Dec Code Fl Ts Low Buf Fit Sender Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(High:forall b len,reg b len ->w2n bs<=w2n b)by(intros b len[[[[_ H]|[->_]]|[->_]]|[->_]];lia).
assert(Own:w2n bs<=w2n(YD bs) ->reg(YD bs)64).
{ intro H;left;left;left;split;[apply QhH.active_key_region|exact H]. }
destruct(YelF input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:YcH bs pl rows n bo arr ts log buf reg en)by(change(YcH bs pl rows n bo arr ts log buf reg(Yl en));rewrite InFrame;exact L).
assert(Lse:YcH bs pl rows n bo arr ts log buf small en)by(change(YcH bs pl rows n bo arr ts log buf small(Yl en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(YhkX input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:Yif ts storage en)by(change(Yif ts storage(Yl en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:YcH bs pl rows n bo arr ts log buf reg bound)by(change(YcH bs pl rows n bo arr ts log buf reg(Yl bound));rewrite OutFrame;exact Lz).
assert(Eb:Yif ts storage bound)by(change(Yif ts storage(Yl bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(YelG input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yf1 p)Edge)Seen)as Rq.
destruct(YYC start p lower bo M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root Yf1 p))as(J0&_);rewrite J in J0;injection J0 as<-.
destruct(ordinary_edits_preserve_region input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High(conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb))))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Hi.
rewrite(EditWords _ _ a R A ltac:(lia)),(LookupWords _ _ a R A).
change(memory(Yl bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcG7.
Module QcG8.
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
Import QJ QaN QaX QbXm QhI QN QT QZ Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition Yhlc {F}(s:state 64 F) (tx top:word 64) :=w2n tx+400<=w2n top/\ forall p n,Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->forall j,j<w2n n ->w2n(YgW p(n2w j)24)+8<=w2n top.
Lemma Yhld {F}(s:state 64 F)tx top P:Yn s top ->w2n tx+400<=w2n top ->YgOL s tx P ->Yhlc s tx top.
Proof.
intros Hp Fit(L&_);split;[exact Fit|].
intros p n B C j J;destruct(YgOM s tx p n j L B C J)as(h&fp&sp& (H&_) &_&_&End).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;exact End.
Qed.
Lemma Yhle {F}(s t:state 64 F)tx top:Yhlc s tx top -> (forall d,d=208 \/d=216 ->Yj t tx d=Yj s tx d) ->Yhlc t tx top.
Proof.
intros(Fit&Bound)Same;split;[exact Fit|].
intros p n B C;rewrite(Same 208(or_introl eq_refl))in B;rewrite(Same 216(or_intror eq_refl))in C;exact(Bound p n B C).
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
Import panLang.
Import QJ QaN QaX Qas QbXm QN QT QZ Qae Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcG8 Q1s QWH.
Lemma Yhlf {F}(s t:state 64 F)decoded top next fp sp P:YgOL s decoded P ->Yn s top ->YaH t next fp sp ->YbA next fp sp ->w2n top<=w2n next ->(forall a,w2n decoded<=w2n a ->w2n a+8<=w2n top ->memory t a=memory s a) ->YgOL t decoded P/\Yhlc t decoded top.
Proof.
intros(L&Keys)Hp At Ord Grow Words.
pose proof L as(p&n&widths&B&Count&Len&Sum&Stored& (h&f&st&Ap&_&Fit&Bound) &Above).
unfold Yn in Hp;rewrite(proj1 Ap)in Hp;injection Hp as<-.
assert(Header:forall d,d<=216 ->Yj t decoded d=Yj s decoded d).
{ intros d H;apply Words;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Width:forall j,j<w2n n ->memory t(YlR p(n2w j))=memory s(YlR p(n2w j))).
{ intros j J;assert(N:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
apply Words;[specialize(Above _ N);lia|exact(Bound _ N)]. }
split;[split|].
- exists p,n,widths;split;[rewrite Header by lia;exact B|split;[rewrite Header by lia;exact Count|]].
split;[exact Len|split;[exact Sum|split]].
+eapply YbCA;[exact Stored|intros j J;apply Width;lia].
+split;[|exact Above];exists next,fp,sp;split;[exact At|split;[exact Ord|split;[lia|intros j J;specialize(Bound j J);lia]]].
- intros q count Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q count Q N j J)as(key&Cell&K);exists key;split;[|exact K].
destruct(YgOM s decoded q count j L Q N J)as(h' &_&_& (H&_) &_&Lo&Hi).
rewrite(proj1 Ap)in H;injection H as<-;rewrite Words by lia;exact Cell.
- apply(Yhle s t decoded h(Yhld s decoded h P(proj1 Ap)Fit(conj L Keys))).
intros d[->| ->];apply Header;lia.
Qed.
End QcG9.
Module QcGA.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaN Qas Qva Qav QG Qke QiY QBE Qsu Qy8.
Import FrameIterationWork Qa5.
Import QBf Qai Qcj QbX QaX QIY.
Local Example transaction_environment_observer:forallb(YaG YeU YmP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhlg {F}(start e:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yee e ->lower<=clock e ->Y7 e.
Proof.
intros M B U P At Cut.
refine(Yld YeU start e Yee lower transaction_environment_observer env_init_exclusion eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QcGA.
Module QcGB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr QN QJ Qcy QaT Qau Qat Qck Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import QSG QHG QiG QUL.
Import extra.
Import SiteTracker QbJ.
Import QIY QbX.
Local Example environment_path_slots:first_before(Yfu "price")YeU(Ydm false)=Some Yf1/\ spine_slot YeU(strlit "tx")(Ydm false)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QSG Qcy.
Definition Yhlh {F}(s:state 64 F)bs pl rows n bo arr:=forall tx log buf,Ya2 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Lemma Yhli {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ya2 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHD s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yhlh s bs pl rows n bo arr.
Proof.
intros(h&old&fresh&_&_&_&_&_&_&Ts&Bl&Tr&_&Gr&_)Gap tx' log' buf' (h' &os&fs&_&_&_&_&_&_&Ts' &_)top xs ys B T G.
rewrite Ts in Ts';injection Ts' as<-.
destruct(YqQ s h top bs tx _ _ old fresh xs ys _ _ Bl Tr Gr B T G)as(<- & <-).
exact(Gap h old fresh Bl Tr Gr).
Qed.
End QcGB.
Module QcGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qae QN QT QU QQ Qac QJ QbX QaX QVQ QaR Qab Qw9 QiG Qb13 Qlf Qb17 Qaf Qb16 Qb1K Qaq Qb14 QD1 Qb2H QbD Qbf QaN Qb1L Qbp.
Import alignment.
Import Qb2I.
Import SiteTracker QcT QeZ Qav Qrd Qad QbD Qdu Qag QaP Qcm QqB Qbb Qan.
Import Q7X Qb2J QA1 Qb2M Qb2K Qb2L Qaj Qb16 Qb13 Qb2H Qbf Qbp QD1 Qb14 Qb17 Qb1L Qb1K QaN Qdl Qc4.
Import finite_map alist.
Import QN QT QJ Qaf Qav Qaq QaI Qaj.
Import asm.
Import Qaf QU QhK QaN QaX Qa3 Qa6 Qad Qaj Qbb QQ QbJ.
Import lemmas.
Import QhC QtE Qbp QnV Qh8 Qag QfC Qac QaP Qcm Q2W Qan QU QaGF.
Import SiteTracker Qws QeN QqW Q7X Qb17 Qb1J Qbc.
Import Qb1K QD1 Qdl Qae Qb1L QbD Qb1M Qb2I Qb2J Qb2K Qb2L Qlf QA1 QHG QiG Qb13 Qb16.
Import extra.
Import QJ Qav QQ QaX QU QN QT Qad Qac Qaq Qaf Qaj Qan Qcm Qlf Qae QiG Qb1L QD1 QaN Qbp Qbc Qb2x Qb2y Qb2v Qag Qb14 Qb16.
Import Qb2i Qb2K Qb2M Qb2J Qb2I SiteTracker Q2W Qex QcT Qro Qb3e.
  Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition Y5A:=Eval vm_compute in before_mark Yl4 YvF.
Definition Yhlj:=Eval vm_compute in Yecy prefix_leaf Yl4 Y5A.
Definition word_local(x:varname):bool:=existsb(fun n=>bool_decide(n=x))(map strlit["al_addrs";"nal";"al_keys";"nkeys";"index";"txh"]).
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition Yhlk(sh:shape):bool:=match sh with Comb(One::One::_)=>true|_=>false end.
Definition Yhll(x:varname)(sh:shape):bool:=(negb(word_local x) ||is_one sh) && (negb(bool_decide(x=strlit "intrinsic")) ||Yhlk sh).
Example guest_store_good:forallb(YcLz Yhll)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yhlm(v:exp 64):bool:=match v with|Var Local x=>word_local x|Op _ _|panLang.Const _=>true|panLang.Load One _=>true|RField i(Var Local x)=>bool_decide(x=strlit "intrinsic") &&(i<?2) |_=>false end.
Definition Yhln(q:prog 64):=match q with|panLang.Store(Op asm.Add[Var Local k;panLang.Const c])v=>bool_decide(k=strlit "te") &&(w2n c<?193) &&Yhlm v|_=>false end.
Example listed_checks:forallb(Yecw prefix_leaf(fun f=>Yecs f||YejQ f))(spine_pieces Yl4 Y5A)=true/\ forallb(fun q=>negb(Yecv q) ||Yhln q)Yhlj=true/\ forallb YeeN Yhlj=true/\ excludes_site no_mark Y6Z Y5A=true/\fw[]Y5A=true/\YDZ Y5A=true/\ excludes_site no_mark clean Y5A=true/\ forallb(YaG Yhln clean)(functions guestAst)=true/\ forallb(fun k=>forallb(Qag.entry_ok k YeeF)(functions guestAst) &&keeps_key k YeeF Y5A)(map strlit["keccak_st";"keccak_pad"])=true/\ keeps_local(strlit "te")Y5A&&nobind(strlit "te")Y5A=true/\ filter Yeeh Yhlj=[copy_site false;copy_site true] /\ first_mark Yl4 YvF=Some Ykh/\ forallb YekI Yhlj=true/\decls_good Yhll Y5A=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example listed_binding:exists args,Y5A=DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail.
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma one_val(v:panSem.v 64):is_one(shape_of v)=true ->exists w,v=Val w.
Proof. destruct v;cbn;[eauto|discriminate|discriminate]. Qed.
Lemma Yhlo(vs:list(panSem.v 64)):Yhlk(shape_of(RStruct vs))=true ->exists w0 w1 rest,vs=Val w0::Val w1::rest.
Proof.
destruct vs as[|v0[|v1 rest]];cbn;try discriminate.
- destruct v0;cbn;discriminate.
- destruct v0,v1;cbn;try discriminate;eauto.
Qed.
Lemma Yhlp {F}(u:state 64 F)v val:YsZ Yhll u ->Yhlm v=true ->eval u v=Some val ->list.LENGTH(flatten val)<=1.
Proof.
intros G Vo E.
destruct v as[w|k x|es|i e|nm fl|fld e|sh ad|ad|ad|op es|op es|cmp e1 e2|sh e1 e2| | |];cbn[Yhlm]in Vo;try discriminate Vo.
- cbn[eval]in E;injection E as<-;cbn;lia.
- destruct k;[|discriminate Vo].
cbn[eval]in E;pose proof(G _ _ E)as Gx;unfold Yhll in Gx;rewrite Vo in Gx;cbn[negb orb andb]in Gx.
apply andb_true_iff in Gx as(One&_);destruct(one_val _ One)as(w& ->);cbn;lia.
- destruct e as[w|k y|es|j e'|nm fl|fld e'|sh' ad|ad|ad|op es|op es|cmp e1 e2|sh' e1 e2| | |];try discriminate Vo.
destruct k;[|discriminate Vo].
apply andb_true_iff in Vo as(Nm&Lt);apply bool_decide_spec in Nm;subst y;apply N.ltb_lt in Lt.
cbn[eval]in E;destruct(FLOOKUP(locals u)(strlit "intrinsic"))as[val0|]eqn:L;[|discriminate E].
pose proof(G _ _ L)as Gx;unfold Yhll in Gx;rewrite(proj2(bool_decide_spec _)eq_refl)in Gx.
apply andb_true_iff in Gx as(_&Ph);cbn[negb orb]in Ph.
destruct val0 as[w|vs|nm fl];try discriminate E.
destruct(Yhlo vs Ph)as(w0&w1&rest& ->).
destruct(_<? _)%N in E;[|discriminate E];injection E as<-.
assert(I:i=0 \/i=1)by lia;destruct I as[->| ->];cbn;lia.
- destruct sh;try discriminate Vo;cbn[eval]in E.
destruct(is_wf_shape _ _);[|discriminate E];destruct(eval u ad)as[vv|];[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _);[injection E as<-;cbn;lia|discriminate E].
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _);[|discriminate E];match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate E].
destruct(wordLang.word_op _ _);cbn in E;[injection E as<-;cbn;lia|discriminate E].
Qed.
Lemma Yhlq q:Yhln q=true ->exists c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v/\w2n c<193/\Yhlm v=true.
Proof.
intros T;unfold Yhln in T.
repeat match type of T with context[match ?z with _=>_ end]=>destruct z;try discriminate T end.
repeat rewrite andb_true_iff in T;destruct T as((Nm&Lt) &Vo).
apply bool_decide_spec in Nm;subst;apply N.ltb_lt in Lt;eexists _,_;split;[reflexivity|auto].
Qed.
Import Qb2E.
Section Slots.
Context {F:Type}(t:state 64 F)(h te0 st pad x:word 64).
Hypothesis Mt:mapped t.
Hypothesis Ht:Yn t h.
Hypothesis Lt:w2n h<=w2n Yy.
Hypothesis Layout:Yb5 t st pad YG.
Hypothesis Te:Ya t(strlit "te")te0.
Hypothesis Above:w2n YG<=w2n x.
Hypothesis TeBelow:w2n te0+200<=w2n x.
Hypothesis Below:w2n x+8<=w2n h.
Hypothesis Good:YsZ Yhll t.
Local Abbreviation body:=Y5A.
Local Abbreviation P:=(fun u:state 64 F=>memory u x=memory t x).
Lemma slot_same(u v:state 64 F):Yx v=Yx u ->P u ->P v.
Proof. clear TeBelow. intros E;cbv beta;rewrite(f_equal fst E:memory v=memory u);auto. Qed.
Lemma listed_call_in_root q u:reached body t q u ->call_mark q=true ->lreach body t q u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&Root&_).
intros R Mk;destruct(YOX _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Y6Z p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YBS no_mark Y6Z call_clean_calls _ _ _ _(YJ _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:Y6Z f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(YeL call_mark Y6Z call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaS call_mark Y6Z call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk'.
congruence.
Qed.
Lemma listed_dest_fresh q f args u y:reached body t q u ->YN q f args ->Y9z f args=Some y ->memb y call_names=true ->exists p,FLOOKUP(locals u)y=Some(ValWord p) /\w2n h<=w2n p<=w2n Yy.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&Fw&Fl&_).
intros R Here Db My.
assert(Mk:call_mark q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact My).
pose proof(listed_call_in_root q u R Mk)as Lr.
assert(HA:forall z sh f args tl(s:state 64 F),lreach body t(DecCall z sh f args tl)s ->Yedb f=true ->exists hp,Yn s hp/\w2n h<=w2n hp<=w2n Yy).
{ intros z sh f0 args0 tl s Ls Tf.
destruct(YpF Yedl body t s(DecCall z sh f0 args0 tl)(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|split;[lia|exact Lt]])(Yaa _ _ _ _ Ls)Tf)as(hp&Hp&Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(YeeL body t(w2n h)(proj1 Mt)HA[]q u Fw(fun z I=>match I with end)Lr)as(env&Fq&Ok).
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
destruct(Yaj _ _ Cs body t q u(proj1 Mt)Bs At)as(_&Gs).
destruct(Yaj _ _ Cp body t q u(proj1 Mt)Bp At)as(_&Gp).
destruct Layout as(Ks&Kp&Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
  Lemma listed_copy_cursor u high:reached body t(copy_site high)u ->exists keys k,Ya u(strlit "al_keys")keys/\Ya u(strlit "k")(n2w k) /\Ybwb keys k.
Proof. clear TeBelow.
intros At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(listed_call_in_root _ u At Mark)as Lex.
destruct listed_binding as(args&B).
rewrite B in Lex.
destruct(Yl2 _ _ _ _ _ _ _ _ Lex)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return t last(strlit "alloc")args pc ls rt val h(proj1 Mt)eq_refl Enter Run Ht)as ->.
exists h;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord h)(set_locals(locals t)last))u h high); [exact(YI _ _ _ _ Run Mt)|apply YaT|exact Lt|exact Tail].
Qed.
Lemma slot_te_in_root a v u:reached body t(panLang.Store a v)u ->Yhln(panLang.Store a v)=true ->lreach body t(panLang.Store a v)u.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&Root&TeClean&_).
intros R Ft;destruct(YOX _ _ _ _ R)as[Lr|(p&s&f&args&b&ls&rt&Rp&Here&Enter&Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Mt Root;induction Rp;[exact Root|].
exact(YBS no_mark clean clean_calls _ _ _ _(YJ _ _(proj1 Mt)_ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cp;try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YJ _ _(proj1 Mt)_ _ Rp)as Cs.
pose proof(YeL Yhln clean TeClean s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaS Yhln clean TeClean b(set_locals ls(dec_clock s))_ _ Cs Eb(Yaa _ _ _ _ Lb))as Mk.
congruence.
Qed.
Lemma Yhlr q:Yhln q=true -> (forall c v,q=panLang.Store(Op asm.Add[Var Local(strlit "te");panLang.Const c])v ->w2n c<193 ->w2n te0+w2n c<dimword 64/\ (w2n te0+w2n c+8<=w2n x \/w2n x<w2n te0+w2n c)) ->Yea body t P q.
Proof. clear Ht Lt Layout Above Below TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&Keep&_&_&_&Decls).
intros Ts Apart;destruct(Yhlq q Ts)as(c&v& -> &Lc&Vo).
destruct(Apart c v eq_refl Lc)as(Fit&Where).
intros u r w At Pu Run _.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
pose proof(slot_te_in_root _ _ u At Ts)as Lr.
pose proof(Yjk _ _ _ _ _ Keep Lr)as Lte.
assert(Tu:Ya u(strlit "te")te0)by(unfold Ya in*;rewrite Lte;exact Te).
assert(Off:Yzh(strlit "te")(Op asm.Add[Var Local(strlit "te");panLang.Const c])=Some(w2n c))by(cbn[Yzh];destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]).
pose proof(YaeB _ _ _ u te0 Off Tu)as A.
destruct(YcM8 Yhll guest_store_good body t _ u(proj1 Mt)Decls Good At)as(Gu&_).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|]eqn:V;[|injection Run as _<-;exact Pu].
pose proof(Yhlp u v val Gu Vo V)as Len.
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _<-;[|exact Pu].
assert(Ad:w2n(te0+n2w(w2n c))%w=w2n te0+w2n c).
{ rewrite n2w_w2n;unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|exact Fit]. }
cbn[memory set_memory];destruct Where as[Left|Right].
- rewrite(Yen1 _ _ _ _ W x ltac:(rewrite Ad;lia));exact Pu.
- rewrite(YejD _ _ _ _ x W ltac:(rewrite Ad;lia));exact Pu.
Qed.
Lemma Yhls q:Yhln q=true ->Yea body t P q.
Proof.
intros Site;apply(Yhlr q Site);intros c v Eq LtC.
pose proof(w2n_lt x);split;[lia|left;lia].
Qed.
Lemma slot_memcpy q args:List.In q Yhlj ->YeeN q=true ->YN q(strlit "memcpy")args ->YcQ body t P q(strlit "memcpy")args.
Proof. clear TeBelow.
destruct listed_checks as(_&_&_&_&_&_&_&_&_&_&Copies&_).
intros Member In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
assert(On:Yeeh q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Yeeh Yhlj))by(apply filter_In;auto).
rewrite Copies in E;assert(Hq:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct Hq as(high& ->).
assert(Ea:args=Qb1M.copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
destruct(YeeG u v(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[YeeA map List.In];tauto)Enter Run Flow)as(ret& ->).
destruct(listed_copy_cursor u high At)as(keys&k&Keys&K&Room).
pose proof(proj1(YeeQ _ _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold YeeM in Sh;destruct(Yee8 d)as[y|]eqn:Ex;[|discriminate Sh].
assert(Db:Y9z(strlit "memcpy")(d::rest)=Some y)by(unfold Y9z;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(listed_dest_fresh _ _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(YeeH u v(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter ltac:(intros vs dv nv Av D0 N2;rewrite Ea in Av;destruct(Yeei u keys k high vs dv nv Keys K Room Av D0 N2)as(Base&Room' &Fit);split;[pose proof(Base d rest y p(eq_sym Ea)Ex Ly);lia|exact(conj Room' Fit)])Run)as Keep.
cbv beta;rewrite(Keep x Below);exact Pu.
Qed.
Lemma slot_keccak q args:YeeN q=true ->YN q(strlit "keccak256")args ->YcQ body t P q(strlit "keccak256")args.
Proof. clear TeBelow.
intros In Here u b ls rt r v At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt At)as Mu.
destruct(YeeG u v(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[YeeA map List.In];tauto)Enter Run Flow)as(ret& ->).
pose proof(proj2(YeeQ q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]y| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:Y9z(strlit "keccak256")[a1;a2;Var Local y]=Some y)by(vm_compute;reflexivity).
destruct(listed_dest_fresh q _ _ u y At Here Db Sh)as(p&Ly&Lo&Hi).
pose proof(listed_sponge q u At)as(Ks&Kp&As&Ap&Sp1&Sp2).
change(w2n YG)with 2701132496 in Sp2.
pose proof(YeeI u v _ b ls rt ret st pad(fun a=>a=x)(proj1 Mu)Enter Ks Kp As Ap ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(intros a ->;change(w2n YG)with 2701132496 in Above;lia)ltac:(intros vs o Av N2;rewrite(YeeR u y a1 a2 p vs o Ly Av N2);split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])Run)as Keep.
cbv beta;rewrite(Keep x eq_refl);exact Pu.
Qed.
Theorem Yhlt: (forall q,List.In q Yhlj ->Yhln q=true ->Yea body t P q) ->spine_ok body t P Yl4 body.
Proof. clear TeBelow.
intros Stores.
destruct listed_checks as(Check&Only&Shapes&_&_&Fl&_&_&_&_&_&_&Tracked&_).
apply(Yecz body t P slot_same prefix_leaf _ Yl4 _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only Yecs q)eqn:Ro.
+intros u r v A Pu E _;apply(slot_same u v);[|exact Pu].
exact(YdA Yecs Yect q Ro u v r(YJ _ _(proj1 Mt)_ _ A)E).
+apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(Yecs f)eqn:Rd.
+intros u b ls rt r v A Pu(vs&Args&Look&Tick)E _.
pose proof(YJ _ _(proj1 Mt)_ _ A)as Cu;rewrite Cu in Look.
apply(slot_same u v);[|exact Pu].
exact(Yect f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+unfold YejQ in Cal;destruct(YedE f)eqn:Alloc.
*intros u b ls rt r v Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mt Rloc)as Mu.
assert(Family:List.In f Yed5).
{ unfold YedE in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[Yed5 map List.In];tauto. }
destruct(YedD u v f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret& ->).
assert(Tr:Yedl q=true).
{ apply List.forallb_forall with(x:=q)in Tracked;[|exact In].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YekI]in Tracked;rewrite Alloc in Tracked;exact Tracked. }
destruct(YpF Yedl body t u q(w2n h)tracked_observer_checked(proj1 Mt)Fl ltac:(exists h;split;[exact Ht|lia])Rloc Tr)as(hu&Hu&Low&High).
destruct(Yeda u v f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_&Keep&_).
cbv beta;rewrite(Keep x ltac:(lia));exact Pu.
*pose proof Shapes as Shq;apply List.forallb_forall with(x:=q)in Shq;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(slot_memcpy q args In Shq Here).
-- exact(slot_keccak q args Shq Here).
Qed.
Theorem Yhlu a: (forall q,List.In q Yhlj ->Yhln q=true ->Yea body t P q) ->caller_path Yl4 Ykh a YvF t ->memory a x=memory t x.
Proof.
intros Stores Path;pose proof(Yhlt Stores)as Ok.
apply(YeeW body t P Yl4 ltac:(intros s0 t0 E;cbv beta;rewrite(f_equal(@memory _ _)E:memory t0=memory s0);auto) (fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)Ykh a _ t Path(reached_root _ _)Ok);reflexivity.
Qed.
Theorem Yhlv a:caller_path Yl4 Ykh a YvF t ->memory a x=memory t x.
Proof. apply Yhlu;intros q _;apply Yhls. Qed.
End Slots.
End QcGC.
Module QcGD.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import Qc8 Q4B Qdb QaH QZ.
Definition copy_count:prog 64:=Store(increment(strlit "te")(n2w 152))(YwQ 280).
Definition Yhlw:prog 64:=Store(increment(strlit "te")(n2w 144))(YwQ 272).
Definition Yhlx:exp 64:=Cmp asm.NotEqual(Var Local(strlit "issc"))(Const(n2w 0)).
Definition Yhly:=If Yhlx(Seq Yhlw copy_count)Skip.
Definition Yhlz:=match find_binding(strlit "issc")Yag with Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Local Opaque Yi evaluate Yhlz.
Lemma Yhm0 {F} (s t:state 64 F)ret:evaluate(Yh guestFn_tx_is_setcode,s)=(Some(panSem.Return ret),t) ->exists tag,eval s(YwQ 0)=Some(ValWord tag) /\ret=ValWord(if decide(tag=n2w 4)then n2w 1 else n2w 0).
Proof.
intro E;change(evaluate(Seq(If(Cmp asm.Equal(YwQ 0)(Const(n2w 4))) (panLang.Return(Const(n2w 1)))Skip)(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
fold(eval s(YwQ 0))in E;destruct(eval s(YwQ 0))as[[[tag]| |]|]eqn:Tag;try discriminate E.
exists tag;split;[reflexivity|];cbn[asm.word_cmp ValWord]in E;destruct(decide(tag=n2w 4))as[->|Neq].
- change(evaluate(panLang.Return(Const(n2w 1)),s))with(evaluate(panLang.Return(Const(n2w 1)),s))in E.
rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
- assert(Off:bool_decide(tag=n2w 4)=false)by(destruct(bool_decide(tag=n2w 4))eqn:O;[apply bool_decide_spec in O;contradiction|reflexivity]).
rewrite Off in E;rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;rewrite(evaluate_eqn(panLang.Return _))in E;injection E as<- _;reflexivity.
Qed.
Lemma Yhm1 {F} (s t:state 64 F):evaluate(copy_count,s)=(None,t) ->exists te count,Ya s(strlit "te")te/\eval s(YwQ 280)=Some(ValWord count) /\Yj t te 152=panSem.Word count.
Proof.
intro E;destruct(Yug _ _ _ _ E)as(v&V).
destruct(Yhi _ _ _ V)as(count& ->).
destruct(FLOOKUP(locals s)(strlit "te"))as[[[te]| |]|]eqn:Te.
- pose proof(YbS _ _ _ _ _ _(Ybh s _ te(n2w 152)Te)V E)as(_&Store&_).
exists te,count;auto.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
- unfold copy_count in E;rewrite evaluate_eqn in E;cbn[evaluate_body increment eval OPT_MMAP option.OPTION_BIND]in E;rewrite Te in E;discriminate E.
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
Import QJ QG QN QT QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaN.
Import alist.
Import QcGD QZ Qaj QagG QZ9.
Lemma Yhm2 {F}(s t:state 64 F)tx pc ls rt v:code s=Yi ->Ya s(strlit "tx")tx ->Yj s tx 0<>panSem.Word(n2w 4) ->QJ.entry_call s(strlit "tx_is_setcode")[Var Local(strlit "tx")]pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->v=ValWord(n2w 0) /\memory t=memory s.
Proof.
intros C Tx Diff(vs&Args&L&_)Run.
cbn[extra.OPT_MMAP eval]in Args;rewrite Tx in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "tx_is_setcode")=Some([(strlit "tx",One)],(Yh guestFn_tx_is_setcode,One)))by(vm_compute;reflexivity).
destruct(YdRt s _ _ _ _ _ _ _ _ C Fn L)as(-> & -> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(T:Ya en(strlit "tx")tx)by(unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yhm0 en t v Run)as(tag&Read& ->).
assert(Tag:Yj s tx 0=panSem.Word tag)by(exact(YbCZ en tx 0 tag T Read)).
split;[destruct(decide(tag=n2w 4))as[->|];[contradiction|reflexivity]|].
exact(f_equal fst(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_tx_is_setcode)eq_refl en t _ C Run)).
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
Import QU QcGC QcGD QcGE Qch Qbp Qak QI1 SiteTracker QeN Qku QaN QQ QJ Qaf QZ QN Qrd Qlf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yhm3:=before_mark Yl4 Yhlz.
Definition Yhm4:=DecCall(strlit "issc")One(strlit "tx_is_setcode")[Var Local(strlit "tx")] (Seq Yhly Yhm3).
Definition Yhm5(q:prog 64):bool:=match q with|panLang.Store dst _=>match Yzh(strlit "te")dst with Some n=>n=?152|None=>false end|_=>false end.
Example listed_guard_sites:binding_before_sites(Yfu "issc")Yhm5 Y5A=Some Yhm4/\ forallb(fun q=>negb(Yhm5 q))(subs Yhm3)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yhm6 {F}(t:state 64 F):mapped t -> (forall s,caller_path(Yfu "issc")Yhm4 s Y5A t ->exists tx,Ya s(strlit "tx")tx/\Yj s tx 0<>panSem.Word(n2w 4)) ->forall u,~reached Y5A t copy_count u.
Proof.
intros M NonType u At.
assert(Lex:lreach Y5A t copy_count u)by(exact(slot_te_in_root t M _ _ u At eq_refl)).
destruct listed_guard_sites as(Find&NoLater).
destruct(YeXs _ _ _ _ t u _ Find Lex eq_refl)as(s&Path&Tail).
destruct(NonType s Path)as(tx&Name&Diff).
destruct(Yl2 _ _ _ _ _ _ _ _ Tail)as[(Bad&_)|(pc&ls&rt&val&z&Ent&Run&_&Way)];[discriminate Bad|].
pose proof(YJ _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ Path))as C.
destruct(Yhm2 s z tx pc ls rt val C Name Diff Ent Run)as(-> &_).
destruct(lreach_seq _ _ _ _ _ Way)as[(Bad&_)|[Inside|(last&_&Later)]];[discriminate Bad| |].
- destruct(YdMY _ _ _ _ _ _ Inside)as[(Bad&_)|(w&Guard&Child)];[discriminate Bad|].
assert(Off:w=n2w 0).
{ unfold Yhlx in Guard;cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;injection Guard;auto. }
subst w;change(lreach panLang.Skip(set_var(strlit "issc")(ValWord(n2w 0))(set_locals(locals s)z))copy_count u)in Child.
pose proof(lreach_sub _ _ _ _ Child)as Bad;destruct Bad as[Bad|[]];discriminate Bad.
- pose proof(lreach_sub _ _ _ _ Later)as Member.
apply List.forallb_forall with(x:=copy_count)in NoLater;[discriminate NoLater|exact Member].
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
Import QU QcGC QcGD QaN Qan Qcm QQ Qae Qad Qaa Q2W Qlf Qro QZ QJ QN Qrd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yhm7 q:=match q with|panLang.Store dst _=>match Yzh(strlit "te")dst with|Some off=> (off+8<=?152) || (152<?off)|None=>true end|_=>true end.
Example listed_count_writers:filter(fun q=>Yhln q&&negb(Yhm7 q))Yhlj=[copy_count].
Proof. vm_compute;reflexivity. Qed.
Theorem Yhm8 {F}(t a:state 64 F)h te st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb5 t st pad YG ->Ya t(strlit "te")te ->w2n YG<=w2n te ->w2n te+200<=w2n h ->YsZ Yhll t ->(forall u,~reached Y5A t copy_count u) ->caller_path Yl4 Ykh a YvF t ->Yj a te 152=Yj t te 152.
Proof.
intros M H Lim Layout Te Low Room Good No Path;set(x:=(te+n2w 152)%w).
assert(Pos:w2n x=w2n te+152)by(unfold x;apply Yo;pose proof(w2n_lt h);lia).
change(memory a x=memory t x).
apply(Yhlu t h st pad x M H Lim Layout ltac:(lia)ltac:(lia)a);[|exact Path].
intros q InQ Site;destruct(Yhm7 q)eqn:Other.
- apply(Yhlr t te x M Te Good q Site);intros c v ->Size.
cbn[Yhm7 Yzh]in Other;destruct(decide _)in Other;[|contradiction].
apply Bool.orb_true_iff in Other as[A|B];[apply N.leb_le in A|apply N.ltb_lt in B];pose proof(w2n_lt h);split;[lia|left;lia|lia|right;lia].
- assert(InBad:List.In q(filter(fun q=>Yhln q&&negb(Yhm7 q))Yhlj)).
{ apply filter_In;split;[exact InQ|rewrite Site,Other;reflexivity]. }
rewrite listed_count_writers in InBad;destruct InBad as[<-|[]].
intros u r z At _ _ _;exact(False_rect _(No u At)).
Qed.
End QcGG.
Module QcGH.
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
Import QD1 QRv Qan Qcm Qae Qad Qro QUL QU QcGC Qak SiteTracker QeN QaN QQ QJ QZ QN Qlf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGF QcGG Q2W.
Lemma Yhm9 {F} root(start:state 64 F)P early late p q:first_before early late p=Some q ->spine_ok root start P late p ->spine_ok root start P early p.
Proof.
induction p;cbn[first_before spine_ok];intros Found Ok;lazymatch type of Found with context[if early ?node then _ else _]=>destruct(early node)eqn:Hit end;try exact I;lazymatch type of Found with context[if late ?node then _ else _]=>destruct(late node)eqn:Stop end;try discriminate Found.
all:try solve[apply IHp;assumption].
all:destruct Ok as[Head Tail];split;[exact Head|first[eapply IHp2|eapply IHp];eassumption].
Qed.
Example listed_tag_prefix:first_before(Yfu "issc")Yl4 Y5A=Some Yhm4/\ spine_slot(Yfu "issc")(strlit "tx")Y5A=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhmA {F}(t s:state 64 F)h te tx st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb5 t st pad YG ->YsZ Yhll t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->caller_path(Yfu "issc")Yhm4 s Y5A t ->Ya s(strlit "tx")tx/\Yj s tx 0=Yj t tx 0.
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Path.
destruct listed_tag_prefix as(Find&Slots).
split;[unfold Ya;rewrite(Yym _ _ _ _ _ _ Path Slots);exact Tx|].
unfold Yj;rewrite(proj1 WORD_ADD_0).
set(P:=fun u:state 64 F=>memory u tx=memory t tx).
assert(Ok:spine_ok Y5A t P Yl4 Y5A).
{ apply(Yhlt t h st pad tx M H Lim Lay Low ltac:(lia)).
intros q Member Site;apply(Yhlr t te tx M Te Good q Site);intros c v Eq Size.
pose proof(w2n_lt h);split;[lia|right;lia]. }
apply(YeY1 Y5A t P ltac:(intros u v Eq Pu;unfold P in*;rewrite(f_equal(@memory _ _)Eq:memory v=memory u);exact Pu)_ _ _ _ _ Path(reached_root _ _)(Yhm9 _ _ P _ _ _ _ Find Ok));reflexivity.
Qed.
Theorem YhmB {F}(t a:state 64 F)h te tx st pad:mapped t ->Yn t h ->w2n h<=w2n Yy ->Yb5 t st pad YG ->YsZ Yhll t ->Ya t(strlit "te")te ->Ya t(strlit "tx")tx ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->w2n te+200<=w2n h ->Yj t tx 0<>panSem.Word(n2w 4) ->Yj t te 152=panSem.Word(n2w 0) ->caller_path Yl4 Ykh a YvF t ->Yj a te 152=panSem.Word(n2w 0).
Proof.
intros M H Lim Lay Good Te Tx Low Older Room Different Zero Path.
transitivity(Yj t te 152);[apply(Yhm8 t a h te st pad M H Lim Lay Te ltac:(lia)Room Good);[|exact Path]|exact Zero].
apply(Yhm6 t M);intros s Way.
destruct(YhmA t s h te tx st pad M H Lim Lay Good Te Tx Low Older Room Way)as(Name&Same).
exists tx;rewrite Same;auto.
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
Import QJ QN QT Qaf Qbp QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRv QQ Qaa QaZ QaN QY Qb38 Qj6 Qq7 Qb3e Qro QaM QbXp QIY Qak QbXr Q4s Qb3A Qcz QbXS Qf2 QwU.
Definition YhmC(e:exp 64):option N:=match vsize[]e with Some n=>Some n|None=>value_bound e end.
Lemma YhmD {F}(s:state 64 F)e v n:YsZ Yo3 s ->YhmC e=Some n ->eval s e=Some v ->list.LENGTH(flatten v)<=n.
Proof.
intros Good Bound E;unfold YhmC in Bound;destruct(vsize[]e)eqn:Static.
- injection Bound as<-;rewrite(Ydgv[]s e v n0 ltac:(intros x sh Bad;discriminate Bad)E Static);lia.
- rewrite Qq7.LENGTH_length;exact(Yd9E s e n v Good Bound E).
Qed.
Fixpoint bounded_record_prefix(n:nat)(key:mlstring)(limit:N)(mark:prog 64->bool)(p:prog 64) :option(prog 64):=match n with O=>Some p|S rest=>match p with Seq put tail=>if mark p then None else match YelL key put with Some(off,e)=>match YhmC e with Some count=>if w2n off+8*count<=?limit then bounded_record_prefix rest key limit mark tail else None|None=>None end|None=>None end|_=>None end end.
Theorem YhmE {F} n key limit mark p tail:bounded_record_prefix n key limit mark p=Some tail ->forall(s cut:state 64 F)base a,mapped s ->YsZ Yo3 s ->Ya s key base ->w2n base+limit<=w2n a ->evaluate(before_mark mark p,s)=(None,cut) ->exists u,reached p s tail u/\evaluate(before_mark mark tail,u)=(None,cut) /\ locals u=locals s/\globals u=globals s/\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn[bounded_record_prefix];intros Found s cut base a M Good K High Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(YelL key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(YhmC rhs)as[count|]eqn:Width in Found;[|discriminate Found].
destruct(w2n w+8*count<=?limit)eqn:Bound in Found;[apply N.leb_le in Bound|discriminate Found].
cbn[before_mark]in Run;rewrite Off in Run;destruct(Ya1 _ _ _ _ Run)as(mid&Put&Rest).
pose proof(YelM _ _ _ _ Id)as ->.
destruct(Y2z _ _ _ _ Put)as(v&Val).
pose proof(YhmD s rhs v count Good Width Val)as Len.
destruct(Yen2 s mid _ rhs(base+w)%w v M(Ybh s _ _ w K)Val Put)as(G&W).
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite<-(n2w_w2n w)at 1;apply Yo;pose proof(w2n_lt a);lia).
specialize(W a ltac:(rewrite D;lia)).
pose proof(proj1(Ybl _ _ _ _ Put))as L.
assert(Km:Ya mid key base)by(unfold Ya;rewrite L;exact K).
assert(Gm:YsZ Yo3 mid)by(unfold YsZ;rewrite L;exact Good).
destruct(IH _ Found mid cut base a(YI _ _ _ _ Put M)Gm Km High Rest)as(u&Site&E&Lu&Gu&Wu).
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
Example environment_authorization_fields:bounded_record_prefix 6(strlit "te")152 YEd YbxD=Some YgOR.
Proof. vm_compute;reflexivity. Qed.
Theorem YhmF {F}(s u:state 64 F)te:mapped s ->YsZ Yo3 s ->Ya s(strlit "te")te ->w2n te+152<dimword 64 ->caller_path YEd Yn8 u YbxD s ->memory u(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Fit Path;set(a:=(te+n2w 152)%w).
assert(Pos:w2n a=w2n te+152)by(unfold a;apply Yo;lia).
destruct(YfM _ _ _ _ _ Path)as(cut&Run&Same).
destruct(YhmE _ _ _ _ _ _ environment_authorization_fields s cut te a M Good Te ltac:(lia)Run)as(mid&Visit&Tail&_&_&Words).
destruct array_cut_shapes as(_&_&_&Find&_&_&Mark).
destruct(YelO _ _ _ _ Find mid cut Tail)as(at_array&last&Way&Rem&Mem&_).
rewrite(before_target _ _ Mark),evaluate_eqn in Rem;injection Rem as<-.
assert(C:code mid=Yi)by(exact(YJ _ _(proj1 M)_ _ Visit)).
destruct environment_count_cut as(_&_&Check).
assert(No:YbkE YgOR mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(YgNQ _ _ _ mid a _ _ _ _ C(YcSu _ _ mid a C No 8)Way(reached_root _ _)Check)as Word.
change(memory u a=memory s a);rewrite<-(f_equal fst Same:memory cut=memory u),Mem,Word;exact Words.
Qed.
Import Qb2F Q2W QaX Qac Qku Qae Qad.
Theorem YhmG {F}(s u t:state 64 F)te array n:mapped s ->YsZ Yo3 s ->Ya s(strlit "te")te ->w2n te+200<=w2n array ->caller_path YEd Yn8 u YbxD s ->Yn u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) -> (n+1)*8<dimword 64 ->follows_route(binding_tail::YbwD)Yn8 u YvF t ->memory t(te+n2w 152)%w=memory s(te+n2w 152)%w.
Proof.
intros M Good Te Gap Path Hu Limit Nal Fit(q&b& [= <-] &Edge&Build).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))as Mu.
destruct(Ybwo u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
assert(Off:w2n(te+n2w 152)%w=w2n te+152)by(apply Yo;pose proof(w2n_lt array);lia).
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))).
rewrite(YejI b t array(te+n2w 152)%w Mb Arr ltac:(lia)Build),Mem.
exact(YhmF s u te M Good Te ltac:(pose proof(w2n_lt array);lia)Path).
Qed.
Import QaNX QZ.
Example environment_allocation_sizes:decls_good Yo3 Yee=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhmH {F}(e u t:state 64 F)te array n:mapped e ->YsZ Yo3 e ->Yn e te ->aligned 3 te ->w2n te+200<=w2n array ->caller_path YEd Yn8 u Yee e ->Yn u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) -> (n+1)*8<dimword 64 ->follows_route(binding_tail::YbwD)Yn8 u YvF t ->Yj t te 152=Word(n2w 0).
Proof.
intros M Good Hp Al Room Path Hu Limit Nal Fit Route.
pose proof(proj2 after_edit_shape)as Shape;rewrite Shape in Path.
destruct(YRf YEd Yn8 u e(strlit "te")One(strlit "te_new") []YbxD eq_refl Path)as(pc&ls&rt&val&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yak e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YcRf(set_locals ls(dec_clock e))z te val(proj1 M)Hp Al ltac:(pose proof(w2n_lt array);lia)Run)as(-> &Zero).
lazymatch type of Tail with caller_path _ _ _ _ ?state=>set(b:=state)in*end.
rewrite<-Shape in Edge.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as At.
pose proof(proj1(YcM8 Yo3 guest_sizes_good _ _ _ _(proj1 M)environment_allocation_sizes Good At))as Gb.
assert(Tb:Ya b(strlit "te")te)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Yj;rewrite(YhmG b u t te array n(path_mapped _ _ _ _ M At)Gb Tb Room Tail Hu Limit Nal Fit Route);exact Zero.
Qed.
End QcGI.
Module QcGJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad QZ Qae QN QT QU QQ Qac QG QJ Qak Qas QbX QaX QVQ QY QaR Qab QaJ Qai Qlj Qw9 QiG Qpb QIY Qb13 Qlf Qb17 Qaf Qb16 Qaq Qb14 QD1 QaN Qku Qb1L.
Import alignment.
Import Qb2I Qaa.
Import SiteTracker QcT Qdn Qd4 Qav Qad Qdu Qag QaP QqB Qbb Qan.
Import Q7X Qb2J QA1 Qb2K Qb16 Qku Qb13 QD1 Qb14 Qb17 Qb1L QaN Qc4 QIY.
Import finite_map alist.
Import QN QT QJ Qaf Qav Qaq QaI QG Qak.
Import asm.
Import Qaf QU QhK QaN QaX QZ Qa3 Qa6 Qas Qad Qaa Qbb QQ QbJ.
Import lemmas.
Import QaM QhC QtE QnV QY Qh8 Qag QfC Qy3 QhI Q8n Q8V Qac QaP Q2W Qan Qaa QU Q4J.
Import SiteTracker Qws QeN QqW Q7X Qb17 Qbc.
Import QD1 QG Qae Qb1L Qb2I Qb2J Qb2K Qlf QIY QA1 QHG QiG Qb13 Qb16 Qku.
Import extra.
Import QG QJ QQ QU QN QT Qad Qac Qaq Qdn Qaf QY QaJ Qan Qae QiG Qb1L QD1 QaN Qbc Qai Qb2s Qb35 Qku Qb3C Qb14 Qb16 Qca.
Import Qb2i Qb2K Qb2J Qb2I QRL SiteTracker QcT.
Import Qb2c Qb2Z QcGC QbXr QbXs QbXc Q8V Q8n QbXa Qb2O Qfa Qut QbH Qcg QoF Qag Q4s Q2W QIY QaX QRv QUL Qav Qc4 Qro Qak Qlf QhI Qb3J Qb37 Qcj QalW Qfm Qar QRO QiY QfT QbXm QaXW Qas QZ Qaa.
Open Scope N_scope.
Fixpoint route_marks_off(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>negb(mark p) &&(match d with seq_second|binding_tail|declaration_tail=>true|_=>false end) &&match descend d p with Some q=>route_marks_off rest mark q|None=>false end end.
Example lr_checks:first_before YEd Yl4 Yee=Some Yn8/\ first_before(Yfu "al_keys")Yl4 Yn8=Some YvF/\ route_marks_off(binding_tail::YbwD)(Yfu "al_keys")Yn8=true/\ spine_slot Yl4(strlit "al_addrs")YvF=true/\spine_slot Yl4(strlit "nal")YvF=true/\ spine_slot(Yfu "al_keys")(strlit "te")Yn8=true/\ check_marks[]YvF=true/\Yg2 YvF=true/\ excludes_site YmN YE6 YvF=true/\ forallb(YaG(Yfu "m")Qc4.writer_family)(functions guestAst)=true/\ Yfu "m" Ykh=true/\ keeps_key(strlit "heap_ptr")(fun _=>false)YVo=true/\ decls_good Yhll QG.entry_call=true/\ spine_slot Yl4(strlit "nkeys")YvF=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhmI {F} mark target(u s:state 64 F)k sh e b:mark(Dec k sh e b)=false ->caller_path mark target u(Dec k sh e b)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Lemma YhmJ {F} ds mark goal(t:state 64 F):forall p s,route_marks_off ds mark p=true ->unique_route ds mark p goal ->caller_path mark goal t p s ->follows_route ds p s goal t.
Proof.
induction ds as[|d rest IH];intros p s Off U Path.
- cbn[unique_route]in U;destruct U as[->Mk].
inversion Path;subst;first[split;reflexivity|congruence].
- cbn[route_marks_off]in Off;repeat rewrite andb_true_iff in Off;destruct Off as((Nm&Kd) &Rest).
apply negb_true_iff in Nm.
cbn[unique_route]in U;destruct(descend d p)as[q|]eqn:D;[|contradiction].
destruct d;try discriminate Kd;destruct p;try discriminate D;cbn[descend]in D;injection D as<-.
+destruct(Ywy _ _ _ _ _ _ Nm Path)as(mid&E&P').
exists p2,mid;split;[reflexivity|split;[exact(seq_right_run _ _ _ _ E)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(YhmI _ _ _ _ _ _ _ _ Nm Path)as(v&Ev&Sh&P').
eexists _,_;split;[reflexivity|split;[exact(dec_run _ _ _ _ _ _ Ev Sh)|exact(IH _ _ Rest(proj2 U)P')]].
+destruct(YRf _ _ _ _ _ _ _ _ _ Nm Path)as(pc&ls&rt&val&z&_&_&Edge&P').
eexists _,_;split;[reflexivity|split;[exact Edge|exact(IH _ _ Rest(proj2 U)P')]].
Qed.
Definition YhmK(p:prog 64):=match p with|DecCall k One f _ _=>bool_decide(k=strlit "al_addrs") &&bool_decide(f=strlit "alloc") |_=>false end.
Example array_alloc_closed:forallb(YaG YhmK YmP)(functions guestAst)=true/\ forallb(YaG YhmK YjP)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhmL {F}(start u:state 64 F)lower hp:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn8 u ->lower<=clock u ->Yn u hp ->aligned 3 hp/\w2n hp<=w2n Yy.
Proof.
intros M B U P At Cut Ptr.
destruct array_alloc_closed as(C&I).
assert(A:Y7 u).
{ refine(Yld YhmK start u Yn8 lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_&_&_&Al&_).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;exact(conj Al Lim).
Qed.
Lemma YhmM {F}(a sn s1:state 64 F)mv tab:mapped a ->Yn a mv ->w2n mv<=w2n Yy ->reached Ykh a Yuk sn ->child_run Yuk sn YMb s1 ->Yn sn tab -> (forall k,k<>strlit "aa" ->k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals a)k) /\w2n mv+176<=w2n tab<=w2n Yy/\ forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(YelK a sn(proj1 M)At)as(cont&bound& [= <-] &Binds&Tail).
change(follows_route(List.repeat seq_second 7)Y1G bound Yuk sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]Y1G)a Y1G bound)in Binds.
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~QJ.entry_call a(strlit "msg_new")[]Y1G ls rt).
{ intros ls rt(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(Yelg a bound(strlit "m")(strlit "msg_new")[]Y1G mv M H Lim eq_refl Diff Binds)as(pc&ls&rt&ret&z& (vs&Args&Look&Tick) &Run& -> &Older&top&Top&Grow&Max).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(msg_new_heap(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt& ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in*.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Run M)).
destruct(YelQ 7(strlit "m")176(fun _=>false)Y1G Yuk message_stores_checked b sn mv Tail Mb ltac:(apply YaT)ltac:(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))as(Lsn&Gsn&_&_&Low).
unfold Yn in Htab;rewrite Gsn in Htab;change(Yn z tab)in Htab.
unfold Yn in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(Yeiy mv(n2w 176));change(w2n(n2w 176:word 64))with 176;change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(Yn z top)in Top;unfold Yn in Top;rewrite Htab in Top;injection Top as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~QJ.entry_call sn(strlit "htab_new")(YHL 20 32)YMb ls rt).
{ intros ll rr(vv&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(Yelg sn s1(strlit "aa")(strlit "htab_new")(YHL 20 32)YMb tab Ms ltac:(unfold Yn;rewrite Gsn;exact Htab)Max eq_refl Daa Edge)as(pc2&ls2&rt2&ret2&z2&_&_&E2&Old2&_).
split;[intros k Ka Km;rewrite E2,Yg7 by(intro Q;apply Ka;exact(eq_sym Q));change(FLOOKUP(locals sn)k=FLOOKUP(locals a)k);rewrite Lsn;unfold b;rewrite Yg7 by(intro Q;apply Km;exact(eq_sym Q));reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.
Example loop_keeps:QcT.keeps_local(strlit "al_addrs")YVo=true/\QcT.keeps_local(strlit "nal")YVo=true/\ forallb(Qag.entry_ok(strlit "heap_ptr")(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YhmN {F}(u t:state 64 F)array n:code u=Yi ->Yn u array ->w2n array<=w2n Yy ->Ya u(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->follows_route(binding_tail::YbwD)Yn8 u YvF t ->Yn t(Yac array(n2w((n+1)*8))) /\Ya t(strlit "al_addrs")array/\Ya t(strlit "nal")(n2w n) /\ w2n array+(n+1)*8<=w2n(Yac array(n2w((n+1)*8))) /\w2n(Yac array(n2w((n+1)*8)))<=w2n Yy.
Proof.
intros C H Fit Nl Small(q&u1& [= <-] &Edge&Path).
destruct(Ybwo u u1 array n C H Fit Nl Small Edge)as(A&Room&Limit&_&G&L).
destruct loop_keeps as(Ka&Kn&Closed).
assert(Kloop:Qag.keeps_key(strlit "heap_ptr")(fun _=>false)YVo=true)by(vm_compute;reflexivity).
rewrite address_builder_code in Path.
destruct Path as(q2&w1& [= <-] &E1&q3&w2& [= <-] &E2&q4&w3& [= <-] &E3&q5&w4& [= <-] &E4&_& ->).
inversion E1;subst;match goal with S:?l=(None,_)|- _=>lazymatch l with context[Ybvf]=>destruct(Ybl _ _ _ _ S)as(L1&G1)end end.
inversion E2;subst;inversion E3;subst.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yn8 u)Edge)E1)E2)E3)as Rst.
pose proof(YJ _ _ C _ _ Rst)as Cst.
inversion E4;subst;match goal with R:?f(YVo,?st)=(None,?fin)|- _=>pose proof(Yap(strlit "heap_ptr")(fun _=>false)Closed(YVo,st)Cst Kloop _ _ R)as Kh;pose proof(YeJ(strlit "al_addrs")(YVo,st)Ka _ _ R(or_introl eq_refl))as La;pose proof(YeJ(strlit "nal")(YVo,st)Kn _ _ R(or_introl eq_refl))as Ln end.
cbn[snd]in Kh,La,Ln.
split;[|split;[|split;[|split;[exact Room|exact Limit]]]].
- unfold Yn;rewrite Kh;change(FLOOKUP(globals w1)(strlit "heap_ptr")=Some(ValWord(Yac array(n2w((n+1)*8)))));rewrite G1,G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite La,!Yg7 by(unfold YvE;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity].
- unfold Ya;rewrite Ln,!Yg7 by(unfold YvE;discriminate);rewrite L1,L,FLOOKUP_UPDATE.
destruct(decide _)as[Q|_];[discriminate Q|exact Nl].
Qed.
Lemma YhmO(array:word 64)j:w2n array+8*j+8<dimword 64 ->w2n(YgW array(n2w j)8)=w2n array+8*j.
Proof. intros B;unfold YgW;rewrite word_mul_n2w,Yo;lia. Qed.
  Definition YhmP {F}(u:state 64 F)(array:word 64):=exists n be key,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\ FLOOKUP(globals u)(strlit "be")=Some(ValWord be) /\memory u(be+n2w 32)%w=panSem.Word key/\ w2n key+27<=w2n array/\w2n YG<=w2n key/\ (0<n ->exists tx records,Ya u(strlit "tx")tx/\YTL u tx records array array n/\ Yj u tx 216=panSem.Word(n2w n) /\YcpV u tx).
  Theorem YhmQ {F}(start e a:state 64 F)lower mv tx:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YsZ Yhll start ->reached QG.entry_call start Yee e ->caller_path Yl4 Ykh a Yee e ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->Ya e(strlit "tx")tx ->YgOL e tx(fun k=>w2n YG<=w2n k) -> (forall u array,caller_path YEd Yn8 u Yee e ->Yn u array ->YhmP u array) ->warming_listed_rows a/\exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Proof.
intros M B U Sv Gs Re Path Ta Ha Hl Tx K Inputs.
set(P0:=fun k:word 64=>w2n YG<=w2n k).
destruct lr_checks as(F1&F2&Off&SlA&SlN&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&SlK).
destruct output_floor_checks as(_&Closed&_).
destruct(YwO _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(YJ _ _(proj1 M)_ _ Ru)as Cu.
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(Ybwr start u Yn8 M B eq_refl Ru)as(array&H&ArrLo&_).
assert(Hu:Yn u array)by exact H.
destruct(YhmL start u lower array M B U Sv Ru Tu Hu)as(Al&Lim).
destruct(Inputs u array PE Hu)as(n&be&key&Nl&Small&Be&Cell&Low&BeneK&Rows).
  pose proof K as(L&_).
pose proof L as(p' &n' &ws&_&_&_&_&_& (hp&fp&sp&Ptr&Ok&Room&Region) &_).
assert(Band:YgOT e tx hp).
{ split;[exact Room|].
intros q nn Bq Bn j J;destruct(YgOM e tx q nn j L Bq Bn J)as(hp' &fp' &sp' &Ptr' &_&_&Hi).
destruct Ptr as(Hp&_);destruct Ptr' as(Hp' &_);rewrite Hp in Hp';injection Hp' as<-;exact Hi. }
assert(He:exists h,Yn e h/\w2n hp<=w2n h/\w2n h<=w2n Yy).
{ exists hp;split;[exact(proj1 Ptr)|split;[lia|destruct Ok as(_&Up&_);change(w2n hp<=2952790016)in Up;change(w2n hp<=2952790016);lia]]. }
destruct(YgOV start e u tx hp P0 M Re PE Tx(proj2 K)Band He)as(Txu&Ku).
set(stop:=Yac array(n2w((n+1)*8))).
  destruct(YwO _ _ _ _ _ _ _ PU F2)as(t&PUT&PTA).
pose proof(YhmJ _ _ _ t Yn8 u Off address_array_route PUT)as Route.
destruct(YhmN u t array n Cu Hu Lim Nl Small Route)as(Ht&Aat&Nat&RoomS&LimS).
fold stop in Ht,RoomS,LimS.
assert(ArrStop:w2n array<=w2n stop)by lia.
assert(Rows':n=0 \/exists records,Ya u(strlit "tx")tx/\YTL u tx records array stop n/\YgNo u records n P0).
{ destruct(N.eq_dec n 0)as[Z|NZ];[left;exact Z|right].
destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&_).
unfold Ya in Tx',Txu;rewrite Txu in Tx';injection Tx' as<-.
exists records;split;[exact Txu|split;[exact(YgNw u tx records array array stop n Ins ArrStop)|]].
destruct Ins as(B208&_&_).
pose proof(Ku records(n2w n)B208 G216)as Kr.
rewrite w2n_n2w,N.mod_small in Kr by(change(dimword 64)with 18446744073709551616 in*;lia);exact Kr. }
assert(KeyStop:w2n key+27<=w2n stop)by lia.
assert(Ss:w2n(Yac array(n2w((n+1)*8)))<=w2n stop)by(unfold stop;lia).
assert(Arr:YO1 t stop array(n+1) /\YgNp t array(n+1)P0).
{ destruct Rows' as[Z|(records&Txr&Ins&Kr)].
- exact(YgNv u t tx(n2w 0)array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_introl Z)Route).
- exact(YgNv u t tx records array stop n be key P0 Cu Hu Lim Small Nl Be Cell KeyStop BeneK Ss(or_intror(conj Txr(conj Ins Kr)))Route). }
destruct Arr as(Bounded&Keyed).
  destruct(YgNl start u array M B Ru Hu)as(te0&Teu&TeR).
assert(Tet:Ya t(strlit "te")te0)by(unfold Ya in*;rewrite(Yym _ _ _ _ _ _ PUT SlTe);exact Teu).
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PUT))as Rt.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YejX start e YvF t M B Re(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PUT)))as Lay.
destruct(YcM8 Yhll guest_store_good QG.entry_call start YvF t(proj1 M)Decls Gs Rt)as(Gt&_).
  assert(NoInit:forall q st args,reached YvF t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaS _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
assert(Ft:Yj9(Ylb(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(YnV YvF t(w2n stop)(proj1 Mt)NoInit(Yfu "m")ExM Marks Pure Ft Ykh a(cut_path_reaches _ _ _ _ _ PTA)ObsM)as(ha&Hha&Lha&_).
unfold Yn in Ha;rewrite Ha in Hha;injection Hha as<-.
pose proof(path_mapped _ _ _ _ Mt(cut_path_reaches _ _ _ _ _ PTA))as Ma.
assert(Aa:Ya a(strlit "al_addrs")array)by(unfold Ya in*;rewrite(Yym _ _ _ _ _ _ PTA SlA);exact Aat).
assert(Na:Ya a(strlit "nal")(n2w n))by(unfold Ya in*;rewrite(Yym _ _ _ _ _ _ PTA SlN);exact Nat).
  assert(Nk:exists k,Ya t(strlit "nkeys")(n2w k) /\k<=92274688).
{ destruct(N.eq_dec n 0)as[Z|NZ].
- subst n;exists 0;split;[exact(Yejx u t array Cu Hu Lim Nl Route)|lia].
- destruct(Rows ltac:(lia))as(tx' &records&Tx' &Ins&G216&Lw).
exact(Yek1 u t tx' records array n be key Cu Hu Lim Small Tx' Nl Be Cell Low Ins(or_intror(conj Lw G216))Route). }
split;[|destruct Nk as(k&Nkt&Kb);exists k;split;[unfold Ya in*;rewrite(Yym _ _ _ _ _ _ PTA SlK);exact Nkt|exact Kb]].
  intros sn s1 tab Rsn Edge Htab.
destruct(YhmM a sn s1 mv tab Ma Ha Hl Rsn Edge Htab)as(Loc&Room2&Older).
pose proof(path_mapped _ _ _ _ Ma(reached_child _ _ _ _ _ _ Rsn Edge))as M1.
exists(n2w n);split;[rewrite Loc by discriminate;exact Na|].
split;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616 in*;lia);change(dimword 64)with 18446744073709551616 in Small;lia|].
intros s j Ls Ms Ds Is J.
rewrite w2n_n2w,N.mod_small in J by(change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Bounded j J)as(SlotRoom&key0&Mt0&K27).
destruct(Keyed j J)as(k0&Mk&Pk).
rewrite Mt0 in Mk;injection Mk as<-.
set(slot:=YgW array(n2w j)8)in*.
assert(SlotOff:w2n slot=w2n array+8*j).
{ apply YhmO;change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in LimS;lia. }
assert(As:Ya s(strlit "al_addrs")array).
{ unfold Ya;rewrite(Ls(strlit "al_addrs")ltac:(discriminate)),Loc by discriminate;exact Aa. }
unfold P0 in Pk;change(w2n YG)with 2701132496 in Pk.
exists key0;split;[|split;[change(w2n(n2w 88:word 64))with 88;lia|lia]].
change(eval s(panLang.Load One(indexed_address(strlit "al_addrs")(strlit "i")8))=Some(ValWord key0)).
cbn[eval];rewrite(Yvc s _ _ array(n2w j)8 As Is).
unfold mem_load;cbn[mem_load_f].
assert(Dom:pred_set.IN slot(memaddrs s)).
{ rewrite Ds,(proj2 M1).
unfold slot,YgW;rewrite word_mul_n2w.
apply(Ydhv array(j*8));[change(w2n YG)with 2701132496 in ArrLo;unfold sourceBase;lia|apply N.mod_mul;discriminate|change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in LimS;lia|exact Al]. }
assert(Wf:is_wf_shape(structs s)One=true)by reflexivity.
rewrite Wf;cbn[ValWord];fold slot.
destruct(classical_dec(pred_set.IN slot(memaddrs s)))as[_|No];[|contradiction].
assert(Mid:memory s slot=memory s1 slot).
{ apply Ms;unfold YA;change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in ArrLo;lia. }
assert(Fr:memory a slot=memory t slot).
{ apply(Yhlv t stop te0 Yc2 Yc1 slot Mt Ht LimS Lay Tet ltac:(lia)ltac:(lia)ltac:(lia)Gt a PTA). }
rewrite Mid,(Older slot ltac:(lia)),Fr,Mt0;reflexivity.
Qed.
End QcGJ.
Module QcGK.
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
Import QD1 QRv Qan Qae Qad Qro QUL QU QcGC Qak SiteTracker QeN Qku QaN QQ QY QJ QZ QN Qlf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcGH QcGI QIY QcGJ QbXs QbXr Qb2F Q4s QaX QbXa Qb2O Qfm QG Qai Qac Qlf Q2W Qq7 Qaq QoF Qdn SiteTracker Qav Qd4 Qfa Qc4 QaJ QT QGy.
Example count_pointer_slots:spine_slot YEd(strlit "te")YbxD=true/\ spine_slot(Yfu "al_keys")(strlit "tx")Yn8=true/\ spine_slot Yl4(strlit "te")YvF=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhmR {F}(e u:state 64 F)te:mapped e ->Yn e te ->caller_path YEd Yn8 u Yee e ->Ya u(strlit "te")te.
Proof.
intros M H Path;rewrite(proj2 after_edit_shape)in Path.
destruct(YRf YEd Yn8 u e(strlit "te")One(strlit "te_new") []YbxD eq_refl Path)as(pc&ls&rt&val&z& (vs&_&L&_) &Run&_&Tail).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yak e _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(QGy.new_environment_heap_prefix(set_locals ls(dec_clock e))z val(proj1 M)Run)as(h&Name& -> &_).
change(Yn e h)in Name;unfold Yn in H,Name;rewrite H in Name;injection Name as<-.
unfold Ya;rewrite(Yym _ _ _ _ _ _ Tail(proj1 count_pointer_slots)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YhmS {F}(start e a:state 64 F)lower tx te:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YsZ Yo3 e ->YsZ Yhll start ->reached QG.entry_call start Yee e ->caller_path Yl4 Ykh a Yee e ->lower<=clock a ->Ya e(strlit "tx")tx ->Yn e te ->w2n YG<=w2n tx ->w2n tx+8<=w2n te ->Yj e tx 0<>panSem.Word(n2w 4) -> (forall u array,caller_path YEd Yn8 u Yee e ->Yn u array ->exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64) ->Ya a(strlit "te")te/\(forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yj a te 152=panSem.Word(n2w 0).
Proof.
intros M Base U P Ge Gs Re Path Time Tx Hte Low Old Tag Count.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct lr_checks as(F1&F2&Off&_&_&SlTe&Marks&Pure&NoMem&ExM&ObsM&_&Decls&_).
destruct(YwO _ _ _ _ _ _ _ Path F1)as(u&PE&PU).
destruct(YwO _ _ _ _ _ _ _ PU F2)as(t&PT&PA).
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ PE))as Ru.
pose proof(reached_trans _ _ _ _ _ _ Ru(cut_path_reaches _ _ _ _ _ PT))as Rt.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
pose proof(YhmJ _ _ _ t Yn8 u Off address_array_route PT)as Route.
destruct(Ybwr start u Yn8 M Base eq_refl Ru)as(array&Hu&_).
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ PU));lia).
destruct(YhmL start u lower array M Base U P Ru Tu Hu)as(_&Limit).
destruct(Count u array PE Hu)as(n&Nal&Fit).
pose proof(YhmR e u te Me Hte PE)as Teu.
destruct(YgNl start u array M Base Ru Hu)as(te' &Te' &Room).
unfold Ya in Te';rewrite Teu in Te';injection Te' as<-.
destruct(YbxC start e Yee M Base eq_refl Re)as(h0&H0&_&Limit0&Al).
unfold Yn in Hte;rewrite Hte in H0;injection H0 as<-.
assert(Hlim:w2n te<=w2n Yy)by exact Limit0.
pose proof(YhmH e u t te array n Me Ge Hte Al Room PE Hu Limit Nal Fit Route)as Zero.
destruct(YhmN u t array n(proj1 Mu)Hu Limit Nal Fit Route)as(Ht&_&_&End&EndLim).
assert(Tet:Ya t(strlit "te")te)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ PT SlTe);exact Teu).
destruct count_pointer_slots as(_&TxS&TeS).
assert(Txt:Ya t(strlit "tx")tx).
{ unfold Ya;rewrite(Yym _ _ _ _ _ _ PT TxS),(Yym _ _ _ _ _ _ PE QbXs.environment_tx_slot);exact Tx. }
assert(Head:Yj t tx 0=Yj e tx 0).
{ unfold Yj;rewrite(proj1 WORD_ADD_0).
destruct Route as(q&b& [= <-] &Edge&Build).
destruct(Ybwo u b array n(proj1 Mu)Hu Limit Nal Fit Edge)as(Arr&_&_&Mem&_).
pose proof(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Mb.
rewrite(YejI b t array tx Mb Arr ltac:(lia)Build),Mem.
exact(YgOU start e u tx te M Re PE Hte Old Hlim). }
pose proof(YejX start e YvF t M Base Re(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ PE)(cut_path_reaches _ _ _ _ _ PT)))as Lay.
pose proof(proj1(YcM8 Yhll guest_store_good _ _ _ _(proj1 M)Decls Gs Rt))as Gt.
split;[unfold Ya;rewrite(Yym _ _ _ _ _ _ PA TeS);exact Tet|].
split.
{ intros mv Ha.
destruct output_floor_checks as(_&Closed&_).
assert(NoInit:forall q st args,reached YvF t q st ->YN q(strlit "mem_init")args ->False).
{ intros q st args R Here;pose proof(YaS _ _ Closed _ _ _ _(proj1 Mt)NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
set(stop:=Yac array(n2w((n+1)*8)))in*.
assert(Ft:Yj9(Ylb(w2n stop))t)by(exists stop;split;[exact Ht|lia]).
destruct(YnV YvF t(w2n stop)(proj1 Mt)NoInit(Yfu "m")ExM Marks Pure Ft Ykh a(cut_path_reaches _ _ _ _ _ PA)ObsM)as(h&Hha&Lha&_).
unfold Yn in Ha;rewrite Ha in Hha;injection Hha as<-;lia. }
exact(YhmB t a _ te tx _ _ Mt Ht EndLim Lay Gt Tet Txt Low Old ltac:(lia)ltac:(rewrite Head;exact Tag)Zero PA).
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
Import panLang.
Import QG QJ QY QU Qak QUL QRv Qku QaN QaX Qan Qai Qas QaXW QbXm QQ QN QT QZ Qae Qaa.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcG8 QWH QcG9 QbXs QcG1 QbXk QbXl Q4J Q4s QIY QbXa QbXr QQF Qcj Qav QQK QbX QiY QfT Qbc Qaf Qad.
Local Example array_arena_exclusions:forallb(YaG YEd YmP)(functions guestAst)=true/\ forallb(YaG YEd YjP)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YhmT {F}(start e u:state 64 F)hp array:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yee e ->caller_path YEd Yn8 u Yee e ->Yn e hp ->Yn u array ->w2n hp+200<=w2n array.
Proof.
intros M B Re Path H A.
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YgNl start u array M B Ru A)as(te&Named&Order).
pose proof(YJ _ _(proj1 M)_ _ Re)as Ce.
rewrite(proj2 after_edit_shape)in Path.
destruct(YRf YEd _ u e(strlit "te")One(strlit "te_new") []YbxD eq_refl Path)as(pc&ls&rt&rv&z&Ent&Run&Edge&Tail).
destruct Ent as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yak e _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(YbxF(set_locals ls(dec_clock e))z rv Ce Run)as(ptr&G& -> &_).
change(Yn e ptr)in G;unfold Yn in G;rewrite H in G;injection G as<-.
assert(Keep:spine_slot YEd(strlit "te")YbxD=true)by(vm_compute;reflexivity).
unfold Ya in Named;rewrite(Yym _ _ _ _ _ _ Tail Keep)in Named.
rewrite(YaT _ _ _)in Named;injection Named as<-;exact Order.
Qed.
Lemma YhmU {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn8 u ->lower<=clock u ->Y7 u.
Proof.
intros M B U P At Cut;destruct array_arena_exclusions as(A&I).
refine(Yld YEd start u Yn8 lower A I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem YhmV {F}(start pre e u:state 64 F)lower tx ts array:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yn pre ts ->reached QG.entry_call start Yee e ->Ya e(strlit "tx")tx ->YcpV e tx ->Yhlc e tx ts -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory pre a) ->caller_path YEd Yn8 u Yee e ->lower<=clock u ->Yn u array ->Ya u(strlit "tx")tx/\YgOL u tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx) /\ exists n,Ya u(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\ (0<n ->exists records,Yj u tx 216=Word(n2w n) /\YTL u tx records array array n).
Proof.
intros M B U P Input R Cut Named H Re Te Width Band Words Path Time A.
destruct(YhlP start pre lower tx M R Cut Input Named)as(_&Pre&Keys).
assert(Header:forall off,off<=216 ->Yj e tx off=Yj pre tx off).
{ intros off Bound;pose proof(proj1 Band)as High;unfold Yj;apply Words;rewrite Yo by(pose proof(w2n_lt ts);lia);lia. }
assert(Ke:YgOL e tx(fun key=>w2n YG<=w2n key/\w2n key+20<=w2n tx)).
{ split;[exact Width|];intros q n Q N j J;rewrite Header in Q,N by lia.
destruct(Keys q n Q N j J)as(key&K&Span);exists key;split;[|exact Span].
destruct(YgOM pre tx q n j Pre Q N J)as(h&f&st& (Hh&_) &_&Lo&Hi).
unfold Yn in Hh;rewrite H in Hh;injection Hh as<-;rewrite Words by lia;exact K. }
pose proof(reached_trans _ _ _ _ _ _ Re(cut_path_reaches _ _ _ _ _ Path))as Ru.
destruct(YhmU start u lower M B U P Ru Time)as(h&fp&sp&Ap&Ord).
unfold Yn in A;rewrite(proj1 Ap)in A;injection A as<-.
pose proof Width as(q&count&widths&_&_&_&_&_& (old&f&stack&Ptr&OrdE&Fit&_) &_).
assert(Old:w2n old<=w2n Yy)by exact(proj1(proj2 OrdE)).
pose proof(YhmT start e u old h M B Re Path(proj1 Ptr)(proj1 Ap))as Before.
destruct(Yhlf e u tx old h fp sp _ Ke(proj1 Ptr)Ap Ord ltac:(lia) (fun a _ End=>YgOU start e u a old M Re Path(proj1 Ptr)End Old))as(Ku&_).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(Yym _ _ _ _ _ _ Path environment_tx_slot);exact Te).
split;[exact Tu|split;[exact Ku|]].
destruct(YgOI start u(proj1 M)Ru)as[Zero|(other&n&Name&Nal&Field)].
- exists 0;split;[exact Zero|split;[vm_compute;reflexivity|intros;lia]].
- unfold Ya in Name;rewrite Tu in Name;injection Name as<-.
exists(w2n n);rewrite n2w_w2n;split;[exact Nal|].
destruct(N.eq_dec(w2n n)0)as[->|Nonzero];[split;[vm_compute;reflexivity|intros;lia]|].
destruct(YgOK u tx n h(proj1 Ku)(proj1 Ap)Field ltac:(lia))as(records&Rows&Addr&Max&Bounds).
split;[change(dimword 64)with 18446744073709551616;lia|].
intros Pos;exists records;split;[exact Field|split;[exact Rows|split;[exact Addr|]]].
intros j J;assert(Cast:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt n);lia]).
split;[apply Bounds;lia|].
destruct(proj2 Ku records n Rows Field j J)as(key&K&Low&High).
exists key;split;[exact K|lia].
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
Import panLang.
Import QG QJ QU Qak QRv Qku QaN QaX Qan QaJ Qai QaXW QbXm QQ QN QT Qaw Qah Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QcG8 QWH Q4s QIY QbXr QaJ QQK QbX QiY Qad QcGL QcGJ QcGC QRL Qlf QawV Qro.
Lemma YhmW {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->locals t=locals s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Lemma YhmX input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YsZ Yhll(set_clock k s0).
Proof.
intros D;change(gl_map Yhll(locals s0));rewrite(YhmW _ _ _ D);apply YcM1.
Qed.
Definition YhmY {F}(s:state 64 F)(array:word 64):=exists be key,FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=Word key/\ w2n YG<=w2n key/\w2n key+27<=w2n array.
Theorem YhmZ {F}(start pre e a:state 64 F)lower tx ts:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yn pre ts ->reached QG.entry_call start Yee e ->Ya e(strlit "tx")tx ->YcpV e tx ->Yhlc e tx ts -> (forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->caller_path Yl4 Ykh a Yee e ->lower<=clock a ->forall u array,caller_path YEd Yn8 u Yee e ->Yn u array ->YhmY u array ->YhmP u array/\YcpV u tx/\Ya u(strlit "tx")tx.
Proof.
intros M B U P Input At Cut Named H Re Te Width Band Words Path Time u array Ou Hp(be&key&Be&Key&Low&High).
destruct(YwO _ _ _ _ _ _ _ Path(proj1 lr_checks))as(other&Early&Tail).
pose proof(Y0N _ _ other u _ _ Early Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail));lia).
destruct(YhmV start pre e u lower tx ts array M B U P Input At Cut Named H Re Te Width Band Words Ou Tu Hp)as(Name&K&n&Nal&Size&Rows).
split;[|exact(conj(proj1 K)Name)].
exists n,be,key;split;[exact Nal|split;[exact Size|split;[exact Be|split;[exact Key|split;[exact High|split;[exact Low|]]]]]].
intros Pos;destruct(Rows Pos)as(records&Field&Data);exists tx,records;exact(conj Name(conj Data(conj Field(proj1 K)))).
Qed.
Theorem Yhma input ctxt s0 k pre e a lower tx ts mv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag pre ->lower<=clock pre ->Ya pre(strlit "tx")tx ->Yn pre ts ->reached QG.entry_call start Yee e ->Ya e(strlit "tx")tx ->YgOL e tx(fun key=>w2n YG<=w2n key) ->Yhlc e tx ts -> (forall x,w2n tx<=w2n x ->w2n x+8<=w2n ts ->memory e x=memory pre x) ->caller_path Yl4 Ykh a Yee e ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy -> (forall u array,caller_path YEd Yn8 u Yee e ->Yn u array ->YhmY u array) ->warming_anchor_inputs a.
Proof.
intros D start U P Input At Cut Named H Re Te Keys Band Words Path Time Ha Limit Beneficiary.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B.
assert(Inputs:forall u array,caller_path YEd Yn8 u Yee e ->Yn u array ->YhmP u array).
{ intros u array Ou Hp;exact(proj1(YhmZ start pre e a lower tx ts M B U P Input At Cut Named H Re Te(proj1 Keys)Band Words Path Time u array Ou Hp(Beneficiary u array Ou Hp))). }
destruct(YhmQ start e a lower mv tx M B U P(YhmX input ctxt s0 k D)Re Path Time Ha Limit Te Keys Inputs)as(Rows&Count);exact(conj Count Rows).
Qed.
End QcGM.
Module QcGN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QeW Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qat Qab QU QaP.
Import panLang.
Import Qaw QT QaJ QTL.
Import QaN Qol ProtectedGlobal Qak QD1.
Import Qku Q8x Q8y QHG QiG Qpl Q0d Q5N QcG4 QcG3 QoT Qlj Qc0 QQK QbX Q8z QVl Qgs Qag QeB Qa8 QjB QcFq QbV QcG5 Q69.
Import extra.
Import Qb2q Qb30 SiteTracker QbJ.
Import Qb31 Qb32 Qb35 Qgs QcF3 Q8z QVl Qag QeB Qa8 QHG QcEv QbXZ Qp8 QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaJ Qak QbX Qc0 Qae Qab Qol QiG Qat QeW QaN.
Import Parameters.
Import QeW Qat QG QN QT QJ Qaf QQ QY Qae.
Import QHG Qak Qol Qc0 Qaz Qdk Qai QcG6 QcFF QcFE QbV.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfu "sender").
Local Abbreviation price:= (Yfu "price").
  Lemma Yhmb {F}(en mid:state 64 F):evaluate(Qc0.fresh_tx_call,en)=(None,mid) ->clock mid<clock en.
Proof.
intros Fresh.
pose proof(Ykw _ _ _ _ Fresh)as Positive.
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&val&z&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock z<clock en);lia.
Qed.
  Theorem Yhmc input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->Ya en(strlit "tx")decoded ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path price Yf1 p(Ydm false)m ->lower<=clock p ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->exists key ts log buf dir floor,let regions:=Ynn(Yhla bs pl rows n bo arr ts log buf decoded)key in Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n ts/\ YcH bs pl rows n bo arr ts log buf regions p/\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor/\ FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\ query_owned(Ynn(YpB bs pl rows n bo arr ts log buf)key)key/\ YcH bs pl rows n bo arr ts log buf(Ynn(YpB bs pl rows n bo arr ts log buf)key)p/\ Yn en ts/\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\ exists storage,w2n ts+72<=w2n storage/\Yif ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycn _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhmb _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(YevM start first(lower+1)bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)as(_&Inv&Word&Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(YUe start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists ws;reflexivity)ltac:(intros c ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yag en(Ydm false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc0.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yei2 start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh(proj2 Inv ws eq_refl)Rows)as(Old&Gap).
destruct(Y1g start en m false lower bo arr pl rows n bs ws M B U P At Fresh Tm(proj2 Inv ws eq_refl)Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof(YhlU start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc&key&Head&Heap&Sender&Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor M B U P Mid Head ltac:(pose proof Tm;lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&Ca&Words&La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia) (La _(YhlX m bs pl rows n bo arr ts log buf _(YhlZ m bs pl rows n bo arr ts log buf decoded Region)ltac:(pose proof(proj1 Im)as(_&_&_&_&_&_&_&Span&_);lia) (Gap ts log buf G)))Ca)as(Fit&Q&L&C&RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(other&storage&Sender2&_&Qsmall&Lsmall&_&Sl&Rt&Order).
unfold Ya in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
destruct(Yhkz start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(obj&recip&Dlo& (Obj&_) &_).
unfold Ya in Name,Obj;rewrite Name in Obj;injection Obj as<-.
destruct(Ytq start en m lower M B Site U P Te Fresh)as(top&Htop&Tsm&_&_&_&FreshWords).
pose proof G as(h&_&_&H&_&_&_&Th&_&Gt&_);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah&_&_&Ha&_&_&_&AF&_).
unfold Yn in Heap,Ha;rewrite Heap in Ha;injection Ha as<-.
destruct Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ Code(eq_refl:keeps_key(strlit "bo")YnT Yag=true)FromPre));exact Ob|].
split;[rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ Code(eq_refl:keeps_key(strlit "journal")Ydu Yag=true)FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End QcGN.
Module QcGO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qar Qay Qat Qaa QZ Qab QU QaP.
Import panLang.
Import Qaw QT QaJ QTL.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import QSG Qg2 Qku QHG QiG Qpl Q0d QUL.
Import extra.
Import SiteTracker QbJ Qb7.
Import QIY.
Import QcG6 QcG7 Qb3K Qaz QcG9 QcGA QcG2 QbXm QcG8 Qg2 Q0d QSG QTL QcG4 QoT Qlj QQK QcFq QbV QcG5 Qgs Qbg QaV QcEj QRv QHG Qp8 QUL QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbX Qc0 QZ Qae Qab Qol QiG Qat QaN.
Import Parameters.
Import Qat QG QN QT QJ QQ QY Qae.
Import QHG Qak Qol Qc0 Qaz Qai QcG6 QbV QcGB QcGN.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example environment_path_slots:first_before(Yfu "price")YeU(Ydm false)=Some Yf1/\ spine_slot YeU(strlit "tx")(Ydm false)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem Yhmd input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->Yhlh e bs pl rows n bo arr/\Ypz e bs bo arr/\ (forall a,w2n bo<=w2n a ->w2n a<w2n bo+88 ->w2n a+8<=w2n arr+128 ->w2n(YD bs)+52<=w2n a ->memory e a=memory en a) /\ YU7 e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ YgOL e decoded(fun key=>w2n YG<=w2n key) /\Yhlc e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycn _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhmb _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhkz start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YwO(Yfu "price")YeU _ _ _ _ _ Path(proj1 environment_path_slots))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhmc input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydm false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcEj.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yig _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yhlb input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key decoded storage D U P Ro Site Tail Time BoP J Sponge Bo Arr Dec Code Fl ltac:(lia)Low Size Fit Sender Q L Qs Ls C Above Empty)as(Layout&Words).
pose proof(proj1 Layout)as Group.
pose proof Group as(h&_&_&H&_&_&_&Hroom&_&Ts&_).
assert(Range:forall b len,(b=bo/\len=Ydk bo arr) ->Ynn(Yhla bs pl rows n bo arr ts log buf decoded)key b len)by(intros b len I;left;right;exact I).
assert(Gap:YHD e bs pl rows n bo arr ts log(BuilderKeyBuffer buf)).
{ apply layout_receipt_gap;split;[exact Group|split].
- intros hh Ph b0 len I;exact(proj1(proj2 Layout)hh Ph b0 len(Range _ _ I)).
- intros hh old fresh Ph Bl Tr Gr item I b0 len x l Own Sg;exact(proj2(proj2 Layout)hh old fresh Ph Bl Tr Gr item I b0 len x l(Range _ _ Own)Sg). }
split;[exact(Yhli e bs pl rows n bo arr ts log buf Group Gap)|].
split;[exact(YhlV e bs pl rows n bo arr ts log _ Group Gap)|split].
{ intros a Lo Side Hi After.
rewrite(Words bo(Ydk bo arr)a(Range _ _(conj eq_refl eq_refl))ltac:(unfold YA,Ydk;lia)Lo After).
apply PriceWords;lia. }
unfold Yn in Hts;rewrite(proj1 Ap)in Hts;injection Hts as<-.
assert(Et:Ya e(strlit "tx")decoded).
{ unfold Ya;rewrite(Yym _ _ _ _ _ _ Path(proj2 environment_path_slots)).
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&v&post&_&_&_&_& ->);exact Named. }
assert(Keep:forall a,w2n decoded<=w2n a ->w2n a+8<=w2n hp ->memory e a=memory en a)by(intros a Lo Hi;exact(eq_trans(Words decoded(w2n hp-w2n decoded)a(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))ltac:(unfold YA;lia)ltac:(lia)ltac:(lia))(PriceWords a ltac:(lia)ltac:(right;lia)Hi))).
split.
- exists decoded,recipient,h;split;[exact Et|split;[exact Al|split;[exact RF|split;[exact H|split;[lia|split]]]]].
+unfold Yj;rewrite Keep;[exact Rc| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+destruct KR as[Z|Lo];[now left|destruct Rng as[Z|Hi];[now left|right;lia]].
- exists decoded,hp;split;[exact Named|split;[exact Et|split;[exact(proj1 Ap)|split;[exact Ts|split;[exact Keep|]]]]].
destruct(Yhlg start e lower M B U P(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))Time)as(next&ef&esp&Ep&Eo).
unfold Yn in H;rewrite(proj1 Ep)in H;injection H as<-.
exact(Yhlf en e decoded hp next ef esp _(YhlR start en lower decoded M At Te Input Named) (proj1 Ap)Ep Eo ltac:(lia)Keep).
Qed.
Theorem Yhme input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->YU7 e/\exists decoded ts,Ya en(strlit "tx")decoded/\Ya e(strlit "tx")decoded/\ Yn en ts/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord ts) /\ (forall a,w2n decoded<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) /\ YgOL e decoded(fun key=>w2n YG<=w2n key) /\Yhlc e decoded ts.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code.
exact(proj2(proj2(proj2(Yhmd input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)))).
Qed.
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
Import QJ QN QT Qdz QbX QqP Qma Qvt QCW QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwK QiG.
Import extra.
Import Qagc.
Import Qb26 QVt Qw9 Q1b QHG QYT Qb27.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
End Pipeline.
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
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qvt QCW QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwK QiG.
Import extra.
Import Qagc.
Import Qb26 QVt Qw9 Q1b QHG QYT Qb28 Qb27.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
End Pipeline.
End QcGQ.
Module QcGR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qvt QCW QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import ProtectedGlobal QwK QiG.
Import extra.
Import Qagc.
Import Qb26 QVt Qw9 Q1b QHG QYT Qb27 QcGQ Qb28 Qb29.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
End Pipeline.
End QcGR.
Module QcGS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qdz QbX QqP Qma Qcb Qvt QCW QZ Qae Qad QeS.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbR.
Local Abbreviation heap_bound s:=(forall hp,Yn s hp ->w2n hp<=w2n Yy).
Import Qab QiG Qat QaN QHG Qw9 Qlj Qb3Y.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Ylp bo arr pl rows n bs cells).
Local Abbreviation tables:=(YeXz bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s/\Ypz s bs bo arr).
Variables guard entry_facts entry_interval:state 64 F->Prop.
Local Abbreviation cell s:=(Yj s bo 24).
End Stages.
End QcGS.
Module QcGT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QQ QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX Qmr QaX.
Import extra.
Import QaVC QgJ.
Import asm.
Import lemmas.
Import QaR QVQ QDM QgJ QaVC Qaa.
Theorem Yhmf {F}(s t:state 64 F)arr n pl hp fp sp rv:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->w2n arr+16*n<=w2n hp ->Ycha s arr n pl ->evaluate(Ym3,s)=(Some(panSem.Return rv),t) ->Ycha t arr n pl/\exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp+400<=w2n next.
Proof.
intros M Ptr Ord Extent Rows Run;pose proof(w2n_lt hp)as Dim.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;destruct(Ycpo s t hp fp sp rv a M Ptr Ord Low Run)as(endp&_&_&_&Cell);exact Cell. }
split.
- intros j J;destruct(Rows j J)as(p&l&P&L&R);exists p,l;unfold Ypl in*;rewrite !Keep by(rewrite Yo by lia;lia);auto.
- pose proof(proj1 Ord)as Lower;unfold sourceBase in Lower.
destruct(Ycpo s t hp fp sp rv(n2w 0)M Ptr Ord ltac:(change(8<=w2n hp);lia)Run)as(next&P&O&Fit&_);exists next;auto.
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
Import Parameters.
Import Ast.
Import Qae QN QT QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX.
Import extra.
Import QaVC.
Import asm.
Import lemmas.
Import QaR QVQ QaVC QQK Qaj.
Lemma Yhmg {F}(s t:state 64 F)arr n pl:Yx t=Yx s ->YeuQ s arr n pl ->YeuQ t arr n pl.
Proof.
intros E(Rows&hp&H& (h&fp&sp&Ptr&Ord) &Pl&Size).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
split;[unfold Ycha in*;rewrite Mem;exact Rows|exists hp;split;[unfold Yn;rewrite Gl;exact H|]].
split;[exists h,fp,sp;split;[unfold YaH;rewrite Gl;exact Ptr|exact Ord]|auto].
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
Import Parameters SourceSemantics.
Import Ast.
Import Qae QN QT QQ QG QJ Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaR.
Open Scope N_scope.
Import QaP Qb7 QaN QaX.
Import extra.
Import ProtectedGlobal.
Import Qai Qah.
Import SourceSemantics.
Import Qai QBf Qsu Qaw QaY7 QaP Qgs QVQ Qvb Qah1 Qcj Qbg Qav Qc4.
Local Example loop_after_output: (forallb(cut_entry Yig Y9Z YvT)(functions guestAst)=true/\ Yft Yig Y9Z YvT QG.entry_call=true/\ Yft Yig Y9Z YvT Yen=false/\ forallb(YaG Y9Z Qc4.writer_family)(functions guestAst)=true/\ excludes_site Y9Z Qc4.writer_family YtA=true/\ forallb(YaG Y9Z YP6)(functions guestAst)=true/\excludes_site Y9Z YP6 Yqt=true/\ Y9Z Yas=false/\Y9Z(Seq Yqt YsF)=false/\Y9Z Yen=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhmh input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yen head ->lower<=clock head ->exists bs bo hp,FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals head)(strlit "bo")=Some(ValWord bo) /\ w2n bs+80<=w2n bo/\w2n bo+88<=w2n hp/\Yn head hp/\Y7 head.
Proof.
intros D start U P At Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B.
destruct(YST _ _ start head lower loop_after_output M B U P At Cut)as(bo&out&Bo&Out&H&Path).
destruct(YdV6 input ctxt s0 k out bo D M Out H)as(bs&Before&Stable).
destruct(YdIK _ _ start head lower loop_after_output M B U P At Cut)as(bo' &hp&E&Hp&Gap&Limit).
rewrite Bo in E;injection E as<-.
exists bs,bo,hp;split;[exact(Stable _ _ Path)|split;[exact Bo|split;[exact Before|split;[exact Gap|split;[exact Hp|]]]]].
eapply(Yld Y9Z start head Yen lower);try eassumption;try reflexivity.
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
Import Parameters SourceSemantics.
Import Ast.
Import QZ QN QT QU QQ QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVQ QbX QaX QaJ QaR.
Open Scope N_scope.
Import QaP QaZ QaN QaX QU.
Import extra.
Import Qag QnJ ProtectedGlobal.
Import Qai Qah.
Import SourceSemantics.
Import Qai QBf Qsu Qaw QaY7 QaP Qby Qdz Qaf Qgb Qb64 Qfq Qb66 QQK Qb67 Qb68.
Theorem Yhmi input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start YeuR t ->YeuL start lower ->exists pl arr count bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\YeuW start arr(w2n count)pl/\Ya t(strlit "pl")pl/\ Yj t pl 32=Word arr/\Ya t(strlit "ntx")count/\YeuQ t arr(w2n count)pl.
Proof.
intros D start Prior Saved Cut Root Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
destruct(YeO _ _ _ _ _ _ transaction_pointer_from_history(proj1 M)Root)as(s&Visit&Path).
destruct(YeuP input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Path));lia)Visit Calls)as(pl&bs&n&Pl&Ntx&Front&Small&Block&Floor&Count&Rows).
destruct(YeuH start s t pl bs n lower M Base Prior Saved Visit Path Cut Block Front Floor Pl Ntx Count Rows)as(Pl' &N' &C' &R&hp&Ptr&Low&High).
pose proof R as(Room&arr&cnt&A&L&Bound&Order&Size&Values);rewrite C' in L;injection L as E;change(dimword 64)with 18446744073709551616 in E;rewrite !N.mod_small in E by lia;subst cnt.
exists pl,arr,(n2w n),bs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
split;[rewrite(proj2(Yaj _ _(proj1 QnJ.block_pointer_after_init)YhP s _ t(YJ _ _(proj1 M)_ _ Visit)eq_refl(YdG _ _ _ _ _ Path)));exact Block|].
split;[exact Room|split;[exact Size|split;[exact Order|]]].
split;[exists t,bs;exact(conj Root(conj Pl'(conj N'(conj A(conj Small(conj Front(conj Room(conj Size R))))))))|split;[exact Pl'|split;[exact A|split;[exact N'|]]]].
split;[exact Values|exists hp;split;[exact Ptr|split;[exact(ProofBatch0078.Qb68.YeuV start t lower M Base Prior Saved Root Cut)|lia]]].
Qed.
End QcGW.
Module QcGX.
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
Import QbX QaX.
Import extra.
Import QaVC.
Import asm.
Import lemmas.
Import QaR QVQ QaVC QcGT QQK QaA Qap QcGU.
Theorem Yhmj {F}(start s t:state 64 F)arr n pl:mapped start ->reached QG.entry_call start YdM s ->evaluate(YdM,s)=(None,t) ->YeuQ s arr n pl -> (forall en z ret,reached YdM s Yag en ->evaluate(Yag,en)=(Some(panSem.Return ret),z) ->YeuQ en arr n pl ->Ycha z arr n pl) ->Ycha t arr n pl.
Proof.
intros M At Run Inp Process;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaD YF YdM s)as(k&Work).
destruct(Yahi s t k(proj1 Ms)Run Work)as(d&dz&en&z&tx&ret&dc&pc&D&_&_&Dom&Code&Begin&Mid&End&Exec&_&_&Visit&_).
pose proof(f_equal fst End:memory t=memory z)as Same.
unfold Ycha;rewrite Same;fold(Ycha z arr n pl).
apply(Process en z ret Visit Exec), (Yhmg dz en _ _ _ Mid).
destruct(Yhmg s d arr n pl Begin Inp)as(Rows&h&Hp& (hp&fp&sp&Ptr&Ord) &Below&Fit).
unfold Yn in Hp;rewrite(proj1 Ptr)in Hp;injection Hp as<-.
assert(Md:mapped d)by(split;[rewrite Code;apply Ms|rewrite Dom;apply Ms]).
destruct(Yhmf d dz arr n pl hp fp sp tx Md Ptr Ord Fit Rows D)as(After&next&P&O&Room).
split;[exact After|exists next;split;[apply P|split;[exists next,fp,sp;auto|split;lia]]].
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
Import QN QT QU QG QJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbX QaX.
Import extra.
Import QaTp Qdc.
Import asm.
Import lemmas.
Import QaR QVQ QQK QaJ Qb68 Qb66 Qb67 Qby Qai QaTp.
Import SourceSemantics.
Import QcGW ProtectedGlobal.
Import QaP Qb6A QgC Qd2.
Local Lemma timed_pointer_block input ctxt s0 k init lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Seq Yen YfA)init ->lower<=clock init ->YeuL start lower ->exists arr count pl bs,FLOOKUP(globals init)(strlit "bs")=Some(ValWord bs) /\w2n pl+136<=w2n bs/\w2n arr+16*w2n count<=w2n bs/\(0<w2n count ->w2n pl+136<=w2n arr) /\Yh6 start pl/\Ybc start pl/\YeuW start arr(w2n count)pl/\Ya init(strlit "ptxs")arr/\Ya init(strlit "ntx")count/\YeuQ init arr(w2n count)pl.
Proof.
intros D start Prior Saved Visit Cut Calls.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeO _ _ _ _ _ _ transaction_pointer_path C Visit)as(s&At&Path).
destruct(Yhmi input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Path));lia)At Calls)as(pl&arr&count&bs&Bs&PlFit&Size&Order&Track&Pl&Cell&Num&Table).
assert(Time:lower<=clock s)by(pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Path));lia).
pose proof(Yeua input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Digit.
pose proof(Yeub input ctxt s0 k s pl lower D Prior Saved At Time Pl)as Nibble.
destruct Path as(p&mid& [= <-] &E1&q&last& [= <-] &E2&_& <-);inversion E1;subst;inversion E2;subst.
lazymatch goal with Read:eval s _=Some ?v|- _=>assert(Addr:eval s(Op Add[loc "pl";panLang.Const(n2w 32)])=Some(ValWord(pl+n2w 32)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Pl;reflexivity);pose proof(Ycfo s _ _ _ _ Addr Cell Read)as ->end.
exists arr,count,pl,bs;split;[exact Bs|split;[exact PlFit|split;[exact Size|split;[exact Order|split;[exact Digit|split;[exact Nibble|]]]]]];split;[exact Track|];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact(conj Num Table)].
Qed.
Definition iteration_descriptor_ceiling {F}(iter:state 64 F):Prop:=forall bs p len,FLOOKUP(globals iter)(strlit "bs")=Some(ValWord bs) ->extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len+8<=w2n bs.
End QcGY.
Module QcGZ.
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
Import QbX QaX.
Import extra.
Import asm.
Import lemmas.
Import QaJ QcFm QQK QVe QcFo Qan.
Import QcFp.
Theorem Yhmk {F}(start en:state 64 F)lower(bs tx:word 64):mapped start ->reached QG.entry_call start Yag en ->lower<=clock en -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\ forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len<=w2n bs) ->Ya en(strlit "tx")tx ->exists key,Yj en tx 152=panSem.Word key/\ (key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs) /\ forall hp,Yn en hp ->w2n tx+400<=w2n hp.
Proof.
intros M R Cut Input Named.
destruct(Ycoj start en M R)as(u&At&Edge&G&Mem&_).
pose proof(Yay _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))as Tu.
destruct(Yhkr start u M At(fun iter Site To=>proj1(Input iter ltac:(pose proof(Yay _ _ _ _ To);lia)Site)))as(iter&p&len&base&key&To&Site&Args&Hp&Tx&Cell&K&Low&top&fp&sp&Ptr&Ord&Fit).
pose proof(Yhku u en base(proj1(path_mapped _ _ _ _ M At))Tx Edge)as Local.
unfold Ya in Named,Local;rewrite Named in Local;injection Local as<-.
destruct(Input iter ltac:(pose proof(Yay _ _ _ _ To);lia)Site)as(Bd&Hi).
pose proof(Yhkv iter p len Bd Args)as Floor.
specialize(Hi p len Args).
exists key;split;[unfold Yj in*;rewrite Mem;exact Cell|split].
- destruct K as[Zero|Range];[now left|right;lia].
- intros hp H;unfold Yn in H;rewrite G,(proj1 Ptr)in H;injection H as<-;exact Fit.
Qed.
End QcGZ.
Module QcGa.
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
Import QbX QaX QVQ QaR Qab Qai Qw9 QiG.
Import alignment.
Import QoT QQK Qan QcFq QcGY QcGZ Qaa.
Import extra.
Section Guarded.
Context {F:Type}(start first:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64).
Local Abbreviation guard:=(Ygp first bo arr pl rows n bs ws).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start lower.
Hypothesis P:YB QG.entry_call start lower.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init.
Hypothesis Body:forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v.
Theorem Yhml en(e:state 64 F)tx ts: (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\iteration_descriptor_ceiling iter) ->reached QG.entry_call start Yag en ->lower<=clock en ->Ya en(strlit "tx")tx ->Yn en ts -> (forall a,w2n tx<=w2n a ->w2n a+8<=w2n ts ->memory e a=memory en a) ->exists key,Yj e tx 152=panSem.Word key/\ (key=n2w 0 \/w2n YG<=w2n key/\w2n key+20<=w2n bs).
Proof.
intros Input At Cut Named Hp Keep.
assert(Span:forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\forall p len,extra.OPT_MMAP(eval iter)decode_args=Some[ValWord p;ValWord len] ->w2n p+w2n len<=w2n bs).
{ intros iter Time Site;destruct(Input iter Time Site)as(Bd&Ceiling);split;[exact Bd|].
destruct(Yhky start first lower bo arr pl rows n bs ws M B U P Seed Body iter Site Time)as(_& [_ Catalog] &_).
pose proof(proj1(proj1(Catalog ws eq_refl)))as Bs.
intros p len Args;pose proof(Ceiling bs p len Bs Args);lia. }
destruct(Yhmk start en lower bs tx M At Cut Span Named)as(key&Cell&Range&Fit).
specialize(Fit ts Hp);exists key;split;[|exact Range].
unfold Yj in*;rewrite Keep;[exact Cell| |];rewrite Yo by(pose proof(w2n_lt ts);lia);lia.
Qed.
End Guarded.
End QcGa.
Module QcGb.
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
Import QaD QbXy Q9q Qgs Qag Qby Qaw QHw QFd QbXR Qan Qah QaJ Qa8 QaE QbXw QQ Qac Qai QJ QqQ QY QG Qbx Qae Qak.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.
Import QoC QHv.
Theorem Yhmm input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yag en ->lower<=clock en ->exists be bo key,(Yevl start lower ->YgOb start lower ->memory en(be+n2w 32)%w=Word key) /\w2n YG<=w2n key/\w2n key+27<=w2n bo/\ w2n(be+n2w 32)%w+8<=w2n bo/\forall q t,reached Yag en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\ (forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\ (forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\ (forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
destruct(YIB start en M En)as(initial&head&ordinal&ls&rv&last&Init&ToEn&_).
pose proof(Yay _ _ _ _ ToEn)as Te.
destruct(YgOa input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdG _ _ _ _ _ Route)as ToInit;pose proof(Yay _ _ _ _ ToInit)as Ti.
destruct(YXN start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tb.
destruct(YX5 input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&Digit&Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
assert(KeepAt:forall key allowed q t,forallb(Qag.entry_ok key allowed)(functions guestAst)=true ->keeps_key key allowed YoY=true ->reached Ylm b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(Yaj _ _ Cl _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))K(reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached Ylm b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(Yaj _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")YnT Ylm=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached Ylm b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")YnT Ylm=true)R));exact BoB. }
assert(ToEnF:reached Ylm b Yag en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).
destruct(YgNP input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)as(st&raw&env&hdr&_&_&_&_&EnvName&RawKey&Floor&KeyEnd&cap&Top&Limit&_).
rewrite Be in EnvName;injection EnvName as<-. unfold Yn in Hp;rewrite Hp in Top;injection Top as<-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret Sys.
destruct(Yevo input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier&Init2&_&_&Words).
assert(earlier=initial)by(exact(Yeva start earlier initial M Init2 Init));subst earlier.
  assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ apply(Loop(be+n2w 32)%w hp);[|intros q bs R Bs|exact BoB|exact Room].
- intros p u v E R Ru Run Cv;exact(Sys p u v be E Ru(KeepBe _ _ R)Run Cv).
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydu YoY=true)R)in Bs.
exact(proj2(proj2(proj2(proj2(proj2 Loc))))bs Bs). }
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room). }
now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_&_&_&Skey&Jr&Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs(eq_refl:keeps_key(strlit "bs")Ydu YoY=true)R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk(eq_refl:keeps_key sk_key Ydu YoY=true)R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ(eq_refl:keeps_key(strlit "journal")Ydu YoY=true)R)in N;exact(Jr log N).
Qed.
End QcGb.
Module QcGc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavO Qau QcJ QbC Qbh QaT Qbk Qay Qab QN QT QJ Qae Qavb Qa0 QaP Qa7 Qat.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbC QcJ Qau Qa0 Qbh Qbk Qae Qa7 Qhl QgY QcD QT QJ QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbk QaT.
Import lemmas.
Import QgU QbX QcD Qab Qfq QgY Qat QbC Qbh Qau Qay.
Import alignment.
Import QH9 Qb6R.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yhmn {F}(s:state 64 F)bs pl rows count bo arr tx log buf:=forall hp old fresh,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yd1 s hp(YdC(Ybz bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->forall item,List.In item(old++fresh) ->Yau(YevN bs bo)item.
  Theorem Yhmo {F}(s:state 64 F)bs pl rows count bo arr tx log buf(regions:word 64->N->Prop):YcH bs pl rows count bo arr tx log buf regions s ->Yhmn s bs pl rows count bo arr tx log buf ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->YcH bs pl rows count bo arr tx log buf(fun b n=>regions b n \/YevN bs bo b n)s.
Proof.
intros(Active&Ext&Apart)Gap Lo Room.
pose proof Active as(hp&old&fresh&H&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(BoTop:w2n bo+72<=w2n hp).
{ assert(Owned:YdC(Ybz bs pl rows count log bo arr(BuilderKeyBuffer buf)tx)tx bo 72)by(unfold YdC,Ybz,journal_output_regions,YLV;tauto).
destruct(Bounds _ _ Owned);lia. }
split;[exact Active|split].
- intros h Hh b n[R|(-> & ->)];[exact(Ext h Hh b n R)|].
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;lia.
- intros h o f Hh Bl Tr Gr item In b n c k[R|G]S;[exact(Apart h o f Hh Bl Tr Gr item In b n c k R S)|exact(Gap h o f Hh Bl Tr Gr item In b n c k G S)].
Qed.
  End QcGc.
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
Import Qdr Qai QQ QG QN QJ QaT Qau Qar Qay Qat Qck Qab QcQ QaP.
Import panLang.
Import QT.
Import QaN ProtectedGlobal Qak QD1.
Import Q8x Q8y QHG QiG Q0d Q69 QcG3 Qlj Qc0 QbX Qcb Q8z QcG5.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qpb Qcb Qar Qau QJ QQ Qai Qak QbX Qab QiG Qlj Qay QN QT Qc0 QaX Qw9 QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavO Qau QaT Qay Qab QN QT QJ QQ QG Qar Qavb QcQ QjH QaP Qck Qa7 Qat.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qck Qau Qa7 Qar Qhl QT QJ QQ QaT Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import Qak QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Import lemmas.
Import Qak QgU QbX Qab Qfq Qat Qau Qay Qar.
Import alignment.
Import Qck QcG6 QUc QcGc Qlj Qpb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation mark:=(Yfu "sender").
Local Abbreviation price:= (Yfu "price").
  Theorem Yhmp {F}(start pre m:state 64 F)lower bs pl rows n bo arr c:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc0.fresh_tx_call pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,m) ->YbR pre bo arr pl rows n bs c ->Yky pre bs bo ->w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr ->forall tx log buf,Ya2 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yhmn m bs pl rows n bo arr tx log buf.
Proof.
intros M B U P Cut At Run C Rows KeyBo Order tx log buf Group h os fs _ Bl Tr G item In.
destruct(Yei1 start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Ptr&Bound&Bind&Ready&Fresh).
apply List.in_app_or in In;destruct In as[Io|If].
- exact(Rows tx os Bind Ready item Io).
- intros b k x len(-> & ->)Seg;pose proof(Fresh item If x len Seg);unfold YU;left;lia.
Qed.
  End QcGd.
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
Import panLang.
Import extra.
Import Qb7 Qku QeW QU Qaw QIY Qan Qah QaJ QaE QaN QQ QH9 Qb32 QcEz QcEs Q5N QTL Qb35 QVl QI9 Qai QJ Qab QcFd QY Qar QbXt QG Qay Qak.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.
Theorem Yhmq input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage(reg:word 64->N->Prop):let small:=Ynn(YpB bs pl rows n bo arr ts log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf1 p ->caller_path YeU Yee e Yf1 p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key -> (forall b len,reg b len ->w2n bs<=w2n b) -> (w2n bs<=w2n(YD bs) ->reg(YD bs)64) ->query_owned reg key ->YcH bs pl rows n bo arr ts log buf reg p ->query_owned small key ->YcH bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->Yif ts storage p ->YcH bs pl rows n bo arr ts log buf reg e/\ forall b len a,reg b len ->YA b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YP<=w2n a) ->w2n(YD bs)+52<=w2n a ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YelF input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:YcH bs pl rows n bo arr ts log buf reg en)by(change(YcH bs pl rows n bo arr ts log buf reg(Yl en));rewrite InFrame;exact L).
assert(Lse:YcH bs pl rows n bo arr ts log buf small en)by(change(YcH bs pl rows n bo arr ts log buf small(Yl en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(YhkX input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:Yif ts storage en)by(change(Yif ts storage(Yl en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:YcH bs pl rows n bo arr ts log buf reg bound)by(change(YcH bs pl rows n bo arr ts log buf reg(Yl bound));rewrite OutFrame;exact Lz).
assert(Eb:Yif ts storage bound)by(change(Yif ts storage(Yl bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(YelG input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yf1 p)Edge)Seen)as Rq.
destruct(YYC start p lower bo M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root Yf1 p))as(J0&_);rewrite J in J0;injection J0 as<-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->YA b len a ->w2n bs<=w2n a ->(w2n bo<=w2n a \/w2n log+YP<=w2n a) ->memory v a=memory q a).
destruct(ordinary_edits_regions watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;rewrite(Keep _ _ a Reg A ltac:(destruct Outside;lia));exact(W _ _ _ Reg A Lo Outside))ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(Keep a Lo);exact(W _ _ _ Reg A Lo Outside)) (conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb)))ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside Hi.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(Yl bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A ltac:(lia)ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End QcGe.
Module QRF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT QIY QRv QaN Qay Qp8 Qol Qak QbX QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example price_before_environment:first_before(Yfu "price")YeU(Ydm false)=Some Yf1.
Proof. vm_compute;reflexivity. Qed.
Import Qau QH9 Qcy Qpb.
Import List.
Lemma Yhmr {F}(s:state 64 F)bs pl rows n bo arr ts log buf reg:YcH bs pl rows n bo arr ts log buf reg s ->YuI s bs(fun xs=>forall r,List.In r xs ->Yau reg r).
Proof.
intros((h&old&fresh&Ptr&A&Cap&Bs&Ts&B&T&Bl&Tr&ND&Gr&Bounds) &Fit&Apart)hp xs Bind Ready.
assert(Eq:xs=old).
{ apply(Yvp s hp h bs _ xs old Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
subst xs;intros r I;exact(Apart h old fresh Ptr Bl Tr Gr r(in_or_app _ _ _(or_introl I))).
Qed.
Definition Yhms {F}(s:state 64 F)(bs bo:word 64):=forall env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) ->let a:=(env+n2w 32)%w in w2n a+8<=w2n bo/\w2n(YD bs)+64<=w2n a/\ forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n a.
End QRF.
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
Import Qdr Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qay Qat Qaa QZ Qab QU QaP.
Import panLang.
Import Qaw QT QaJ.
Import QRv QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG Qpl.
Import extra.
Import SiteTracker QbJ.
Import QIY.
Import QcFp QcGK QcGM QcGJ QcGL QcGC Qq7 Qro Qlf QawV QcG4 QoT QQK QcFq QRv QHG Qp8 QG QJ QN QT QU QQ QY Qaw Qah Qai QaJ Qak QbX Qc0 QZ Qae Qab Qol QiG Qat QaN.
Import Parameters.
Import Qat QG QN QT QJ QQ QY Qae.
Import QHG Qak Qol Qc0 Qai QcGO.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Yhmt input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->forall decoded,Ya e(strlit "tx")decoded ->Yj e decoded 152=Word(n2w 0) ->Yj e decoded 0<>Word(n2w 4).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code decoded Name Zero Tag.
destruct(Yhme input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as(_&tx&top&FirstName&Local&_&_&Keep&_&Size&_).
unfold Ya in Name,Local;rewrite Name in Local;injection Local as<-.
assert(F0:w2n(decoded+n2w 0)%w=w2n decoded+0)by(apply Yo;pose proof(w2n_lt top);lia).
assert(F152:w2n(decoded+n2w 152)%w=w2n decoded+152)by(apply Yo;pose proof(w2n_lt top);lia).
unfold Yj in Zero,Tag;rewrite Keep in Zero,Tag by lia.
refine(Yhkx start en lower decoded _ At _ Input FirstName Zero Tag).
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
- pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia.
Qed.
Theorem Yhmu input ctxt s0 k first en m e a lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter) ->reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->caller_path Yl4 Ykh a Yee e ->lower<=clock a -> (forall decoded,Ya e(strlit "tx")decoded ->Yj e decoded 152=Word(n2w 0)) ->exists te,Yn e te/\w2n YG<=w2n te/\Ya a(strlit "te")te/\(forall mv,Yn a mv ->w2n te+200<=w2n mv) /\Yj a te 152=Word(n2w 0).
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Way Ta Null.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as B.
assert(Rm:reached QG.entry_call start(Ydm false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Path))as Re.
destruct(Yhme input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as((tx&key&te&Tx&_&Floor&Hp&Room&_)&decoded&top&Named&Te&Htop&_&Words&Keys&Band).
unfold Ya in Te;rewrite Tx in Te;injection Te as<-.
assert(Different:Yj e tx 0<>panSem.Word(n2w 4)).
{ exact(Yhmt input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code tx Tx(Null tx Tx)). }
assert(Gs:YsZ Yo3 start)by(change(gl_map Yo3(locals s0));rewrite(YhmW _ _ _ D);apply YcM1).
pose proof(proj1(YcM8 Yo3 guest_sizes_good QG.entry_call start Yee e(proj1 M)eq_refl Gs Re))as Ge.
exists te;split;[exact Hp|split;[lia|]].
apply(YhmS start e a lower tx te M B U P Ge(YhmX input ctxt s0 k D)Re Way Ta Tx Hp Floor ltac:(lia)Different).
intros u array Ou H;destruct(YwO _ _ _ _ _ _ _ Way(proj1 lr_checks))as(u' &First&Rest).
pose proof(Y0N _ _ u' u _ _ First Ou)as ->.
assert(Tu:lower<=clock u)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Rest));lia).
destruct(YhmV start en e u lower tx top array M B U P Input At ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Named Htop Re Tx(proj1 Keys)Band Words Ou Tu H)as(_&_&naddr&Naddr&Size&_);exists naddr;auto.
Qed.
End QcGf.
Module QSZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr QN QJ QaT Qau Qay Qat Qab QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import QT.
Import QaN ProtectedGlobal QD1.
Import QHG QiG.
Import extra.
Import SiteTracker QbJ.
Import QiG Qp8 Qw9 QHG Qlf QbX.
Import Qb3Y QcGS QHf QRF.
Definition Yhmv {F}(start site:state 64 F)bo arr pl rows n bs c:=YOR start site bo arr pl rows n bs c(YD bs) /\Yhms site bs bo.
End QSZ.
Module QcGg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qah Qai QQ QG QJ Qae QaT Qau Qat Qab QU Qad QcQ QaP.
Import panLang.
Import Qaw QT QaJ.
Import QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG Qpl.
Import extra.
Import SiteTracker QbJ.
Import QIY QXx Qb2l QcF7 Qw9 QHG Qb2 QRL Qlf Qb3K QHf QaE QcFA QcFB Qdr QaT Qau QcQ QaP.
Import Qp8 QG QJ QT QU QQ Qaw Qah Qai QaJ Qak QbX Qc0 Qcb Qae Qad Qab Qol QiG Qat QaN Qa4.
Import Parameters.
Import Qc0 Qak Qol QHG.
Import QcFF QRL Qat Qae QG QJ Qa4 QaJ Qai QU QT QQ Qah QIY Qlf Qb3K Qad QHf QhX QiG Qcb.
Import words.
Import asm.
Import QT QJ QbX QQ Qai Qc4 Qak QG.
Import alignment.
Import QVQ QaR QaJ QaX Q5u QHG Qol Qc0 Qa4 QaN Qak.
Import Qad Qae QT QU QQ QG QJ Qak QbX QaX QVQ QaR Qab QaJ Qai Qw9 QiG Qcb QcFb QcFc Q2O QoT QcFF.
Open Scope N_scope.
  Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylp bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygp first bo arr pl rows n bs ws u ->Ygp first bo arr pl rows n bs ws v) -> (forall pre mid e a mv,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YU7 e) -> (forall pre mid e,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->Yhjr e bs pl rows n bo arr bo/\YU7 e/\Yg38 e bs/\Yhjt e lower) ->forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->YOR start sc bo arr pl rows n bs ws bo/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbW sc msg 152/\YbW sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm EnvS sc Site TimeS.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yh7c start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tsm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tme.
destruct(YevM start first lower bo arr pl rows n bs ws en M B U P Init Body Ren ltac:(lia))as(Men&Ien&Word&Rows).
destruct(YUe start lower bo arr pl rows n bs(fun c=>c=ws)en mid M B U P Ren Fresh ltac:(lia) (ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Ien)as(Im&Tables).
destruct(ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws(fun c=>c=ws)D U P Beacon TimeB Name Mf Catalog Receipt Seed(ex_intro _ ws eq_refl)ltac:(intros c0 ->;exact Low)Warm en mid sc Ren Ien(conj Word Rows)Fresh Path TimeS Im Tables)as(Lk&_&_&e&PathE&TimeE&_&_&_&_&Cat).
destruct(EnvS en mid e Ren Ien Fresh PathE TimeE)as(Prot&RS&IR&Cnt).
split;[exact(Cat bo BoLo BoArr(conj Prot(conj RS IR))Cnt ws eq_refl)|split;[|exact Lk]].
intros log Js;exact(YhkW en mid sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Fresh Path Js).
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
Import Qdr Qan Qah Qai QQ QG QN QJ QaT Qau Qay Qat Qab QaP.
Import panLang.
Import Qaw QT QaJ.
Import QaN Qol ProtectedGlobal Qak QD1.
Import Qku QHG QiG Qpl.
Import extra.
Import SiteTracker QbJ.
Import QIY.
Import Qb3K QcGB QcGC Qro Qlf QcG4 QoT QQK QcFq QbV QHG Qp8 QG QJ QN QT QQ Qaw Qah Qai QaJ Qak QbX Qc0 Qab Qol QiG Qat QaN.
Import Parameters.
Import Qat QG QN QT QJ QQ.
Import Qak Qol Qc0 Qai.
Import Qp8 Qw9 QHG Qlf Qb3K QcGB QoT QcFq QQK QbX QbV Qb3Y QcGS QHf QcGY QcGa QcFB QcGf QcGO QcGN.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem Yhmw input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let guard:=Ygp first bo arr pl rows n bs ws in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->guard init) -> (forall u v r,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\iteration_descriptor_ceiling iter) ->mapped first ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->forall en m e,reached QG.entry_call start Yag en ->evaluate(Qc0.fresh_tx_call,en)=(None,m) ->caller_path YeU Yee e(Ydm false)m ->lower<=clock e ->Yhlh e bs pl rows n bo arr/\YU7 e/\Yg38 e bs/\Yhjt e lower.
Proof.
intros D start guard U P Init Body Spans Mf Output Low Sponge Bo Arr Code en m e At Fresh Path Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
assert(Input:forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter)by(intros iter T0 R0;exact(proj1(Spans iter T0 R0))).
destruct(Yhmd input ctxt s0 k first en m e lower bs pl rows n bo arr ws D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code)as(Gap&RowsE&Kept&RecipientSeed&tx&ts&Name&Ne&H&Ts&Keep&_).
destruct(Ycn _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhmb _ _ Fresh);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Yhml start first(lower+1)bo arr pl rows n bs ws M B Up Spair Init Body en e tx ts(fun iter Time0 At0=>Spans iter ltac:(lia)At0)At Earlier Name H Keep)as(key&Cell&Range).
split;[exact Gap|split;[exact RecipientSeed|split;[exists tx,key;auto|]]].
intro a;exact(Yhmu input ctxt s0 k first en m e a lower bs pl rows n bo arr ws D U P Init Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code).
Qed.
End QcGh.
Module QJX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6j Qcb QG Qb2 Qai5 Qce QQ Qah QJ QN QT Qac Qab QY QU Qai Qan Qay QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk4 QaoM.
Theorem Yhmx input ctxt s0 k b sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists bo arr pl rows n bs cell,FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\ w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start At Body Cut U P;pose proof(reached_trans _ _ _ _ _ _ At Body)as Sys.
destruct(YeEi input ctxt s0 k sys lower D Sys Cut U P)as(b' &first&bo&arr&pl&rows&n&bs&At' &FirstBody&Same&Which&J&W&Index&hp&directory&parts&keybuf&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yfl start b b'(proj1 M)At At')as<-.
destruct(YdsY input ctxt s0 k sys lower D Sys Cut U P)as(b0&top&ws&lo&hi&base0&r&Site&_&H&Layout&O).
pose proof(Yfl start b b0(proj1 M)At Site)as<-.
pose proof Layout as(_&_&Front&Early&_&Ws&_&Base&_).
destruct W as(Pl&B&Lo&PlEnd&Rlo&Rend&Row&Count).
rewrite B in Base;injection Base as<-.
pose proof O as(Before&_).
pose proof(reached_trans _ _ _ _ _ _ At FirstBody)as First.
assert(Bfirst:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Same;exact B).
destruct(YmX input ctxt s0 k first _ first D First(reached_root _ _))as(owner&Owner&Sk).
rewrite Bfirst in Owner;injection Owner as<-.
assert(KeyEnd:w2n(YD bs)+64<=w2n arr+128).
{ pose proof J as(h0&key&log&_&tab&_&K&_&_&_&LoLog&JEnd&OEnd&_).
rewrite Sk in K;injection K as<-;lia. }
exists bo,arr,pl,rows,n,bs,ws;split;[exact Ws|split;[exact Pl|split;[lia|split;[exact Before|]]]].
apply(Yx4 first b bo arr pl rows n bs ws(path_mapped _ _ _ _ M First)(eq_sym Same)).
split.
- split;[exact Bfirst|split;[exact Lo|split;[exact PlEnd|split;[exact Rlo|split;[exact Rend|]]]]].
change(Yj(Yl first)pl 48=Word rows/\Yj(Yl first)pl 56=Word n).
rewrite Same;exact(conj Row Count).
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell ws ltac:(lia)Before)(conj Buffer KeyReg)))).
Qed.
End QJX.
Module QSE.
Import Qab QaN.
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
Import QwN QbXu Qb2k QeA Qag QoC QqQ QbX QaX QG QQ QN QT QJ QaJ Qai Qac Qgs QY Qaj.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdT Qdz QeO QRO Qaf QcY.
Definition Yhmy(p:prog 64):=YevU p&&negb(YevT p).
Fixpoint history_tail_check(p:prog 64):bool:=if Ylu p then true else match p with|Dec _ _ _ q=>history_tail_check q|Seq a b=>(Ymo no_reads a||Yhmy a) &&history_tail_check b|_=>false end.
Example history_tail_checked:history_tail_check YhP=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhmz {F} root(start fin:state 64 F)target p s(P:state 64 F->Prop): (forall a b,Yx a=Yx b ->P a ->P b) -> (forall a u v,Yhmy a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->caller_path Ylu target fin p s ->history_tail_check p=true ->code s=Yi ->reached root start p s ->clock fin<=clock s/\(P s ->P fin).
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
+eapply Same;[symmetry;exact(Ygj _(@YhD F)_ Read _ _ _ Code H0)|exact Init].
+eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn[history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.
Local Lemma open_declaration {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Theorem Yhn0 input ctxt s0 k initial lower bo off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Seq Yen YfA)initial ->lower<=clock initial ->off+8<=88 ->exists b bret h hret,reached QG.entry_call start Ylm b/\ follows_route YevQ Ylm b(Seq Yen YfA)initial/\ evaluate(YjN,b)=(None,bret) /\reached Ylm b Yjo h/\ Yl h=Yl bret/\clock h<=clock bret/\evaluate(YgE,h)=(None,hret) /\clock initial<=clock hret/\ (FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->memory initial(bo+n2w off)%w=memory hret(bo+n2w off)%w).
Proof.
intros D start M B U P Site Time Small.
destruct(YK9 start initial M Site)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(Yts _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path Ylu(Seq Yen YfA)initial(Seq YjN Yoh)b)in Way.
destruct(Ywy Ylu _ initial b YjN Yoh eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_declaration Ylu _ initial bret(strlit "lasth")One YctU(Seq YCd Yjo)eq_refl Next)as(val&Arg&Valid&More).
destruct(Ywy Ylu _ initial _ YCd Yjo eq_refl More)as(h&Hash&History).
change(caller_path Ylu(Seq Yen YfA)initial(Seq YgE YhP)h)in History.
destruct(Ywy Ylu _ initial h YgE YhP eq_refl History)as(hret&Run&Tail).
assert(Rb:reached Ylm b Yoh bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached Ylm b Yjo h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached Ylm b YhP hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
assert(Cut:clock initial<=clock hret)by(exact(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
exists b,bret,h,hret;split;[exact At|split;[exact Path|split;[exact Beacon|split;[exact Rh|split;[|split;[|split;[exact Run|split;[exact Cut|]]]]]]]].
- exact(YDy(fun x:state 64 HostMemory.HostMemory=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape)) (set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)C)Hash).
- exact(evaluate_clock _ _ _ _ Hash).
- intros Bo;set(addr:=(bo+n2w off)%w).
assert(Same:forall(s t:state 64 HostMemory.HostMemory),Yx s=Yx t ->memory s addr=memory hret addr ->memory t addr=memory hret addr).
{ intros s t E Old;rewrite<-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(Yhmz _ b initial _ _ _(fun s=>memory s addr=memory hret addr)Same _ Tail history_tail_checked(YJ _ _ C _ _ Rt)Rt)eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite<-Old;apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaj _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YnT Ylm=true)R));exact Bo).
pose proof(reached_trans _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(YevV p Class)as[->|[->|Bad]];[| |congruence].
+eapply Yekc;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
+exact(YgOX input ctxt s0 k s t lower bo off D M B U P Visit ltac:(lia)Name Small Step).
Qed.
End QSE.
Module QcGi.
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
Import Qaw QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qbn Qaj Qdu.
Import Qoj Qaa QaU QaG SiteTracker QbO QY QwG.
Import Qxp QUQ QPW Qag Qcl QhK Qak QZ QT Qao Qai Qob Qaf QJ Qab QN QG Qdj Qjd Qjt QQ Qah Qac Qaq Qng QjS.
Import Base.
Import SourceSemantics.
Import QT Qah QaE QQ QbO Qac Qai Qaf Qaq QJ QY QN QG Qay Qak QZ Qao Qbn QaG QjS QcK Qaj.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6 Qaw.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt Qaa QjS QaG QQ Qdu Qaj QG QJ Qaf QN QT Qaq QY QaU QUQ Qao Qag Qcl QZ Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO.
Import QT QN QaP Qao QaG QaI FrameIterationWork QJ Qab.
Import QaC Qbs QQ Qag ProtectedGlobal Qae Qad QY.
Import QZ Qaa Qak Qaq QaU Qac Qaj Qcl Qbn Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG Qaf Qaw QaR Qah Qj5 Qa5 Qer QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QN QJ Qaa Qaw Qah QZ QY Qab QFK Qxe Qaq Qai Qdj Qaf Qag Qcl.
Import QaG Qaj Q8S FrameIterationWork Qer Qgi QaI Qao.
Import Relations.
Import Qbr Qai Qa5 FrameIterationWork QaG Qaa Qer Qa3 QY Qac QZ QaR QaI.
Import panSem.
Import QbF Qao Qaa QZ Qa3 Qab.
Import lemmas.
Import QT QN QQ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QZ Qaa QjF QfC.
Import alignment.
Import Qr6 Qcl QEN Qsu Qcw.
Import QP5 QaG.
Import FrameIterationWork.
Import Qzs Qn2.
Import Qai QT QN QQ QZ Qc2 Qao Qa3 QnV Qa6 Qbn Qak Qaf Qac QY Qah Qaa QG QJ Qae.
Import Qag ProtectedGlobal Qau Qa7.
Import Qab Qaj QK1 QaN QIs Qaq QCE.
Import Qbr.
Import finite_map alist.
Import QN QT QJ Qaf QO2 QG QPC Qof Qaq Qsu QbJ QZ Qao Qak QBm Qaj QQ Qcw Qr6 Qj5 QUU QEN.
Import QY Qa5 FrameIterationWork.
Import Qac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX Qak.
Import Qa5 FrameIterationWork Qvv QyQ QZ QaR QfC.
Import Qa3 Qgi.
Import Qaq Qaf Qdj ProtectedGlobal.
Import QY Qke QiY Qad QN QQ QT QJ.
Import alist.
Import panProps.
Import Qf1 Qva.
Import QBE Qsu Qy8 Qa5 QBf QBF QCt.
Import QlW.
Import MessageFields.
Import QGW.
Import QIH QJd Qdj QuP QbY.
Import Qet QRx QvN.
Import QUR Qgi QbF QAk.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qdu QpX QRT QyY Qb5f Q9O Q9u Qb5g Qb5h QCz.
Import Qcw Qkc QcF QaQ Q2i QcK QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN QaP Qao.
Import Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ Qag ProtectedGlobal Qae Qad QY.
Import QaU Qak Qaq Qac Qaf.
Import Qaj Qul PlacedSites.
Import QwZ Qa6 Qc2 Qbn RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl QGf Qah Qa8 Qeg QcR Qai Qgq Qof QhK QIc QKG QiT QKo QbJ QrT Qcl QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qfq QbC QcJ Qat Qay Qgf QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX QcD QgY QaE Qa7 QlB QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 Qa8 Qj3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QaE QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import QaC QbS QcJ QbC QaQ QeB Qa8 QEc.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qai QY Qbr Qof QaX QaG Qgq QGW.
Import Q4O.
Import QyQ.
Import FrameIterationWork Qer.
Import Qvv Qc2.
Import ProtectedGlobal.
Import Qaj QaI Qaf QG Qah Qag Qcl Qaq QaU QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qak Qcw Qbn Qa3 Qj5 QbF Qaw QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qad Qbb Qao QZ Qa6 Qaa QN QT Qnr QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QkV.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS QaG.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import Qn2 QfJ Qgi Qa5 Q8R QaQ QZ6 QgA QmF QV5.
Import SiteTracker.
Import QaU Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 Qc2 Qbn Qao QEN Qcl Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat QaC.
Import QlB QcR Qj3 QiT QbC Qai.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal.
Import Qa8 QQ QY QaX Qae Qad Qaq Qah QaT QG Qaw QZ Qaa Qac Qak Qaj QgU Qag QbX QcD Qab Qay Qau Qfq QgY QaE Qa7 QcJ QbS Qbs.
Import Ast HostMemory.
Import QIs QbS Qadt.
Import QcJ QbC Qha.
Import QlB.
Import Qay.
Import QaC Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qai Qhi Qgq Qj0 Qh8 QaT Qa8 QaYI Qj3 QcR QiT.
Import QG QaN Qab QbO.
Import Qdj QaI Qaj Qaq Qae Qak Qc4 Qke QUR QaQ Qbs Qad Qlf QeN QmF QY Qom.
Import Qag QAk.
Import Qaw Qah QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT Qaa QZ Qao QQ Qa6 QaG Qgi QtQ Qbb Qa3 Qarf QJ Qaf Qac Qbn Qc2.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6.
Import QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm Qarf Qet QeN QbDQ Qom.
Import Qvm QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import QhS.
Import QXi.
Import QadT Qwf Qgi QbCA.
Import QbD4 QfJ QkI QbF.
Import Qjd Qjt Qaqt.
Import QjS QAk Qkh Q6Z.
Import QgU QcD Qfq QgY.
Import QnV QK1.
Import Qn2.
Import QUg QtQ.
Import Qgq QiY.
Import Qy8 QaCo QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import QO7.
Import Qgv QyQ.
Import ReachKey.
Import Qke QDC QaMp.
Import Qzs.
Import QbS7 QCE.
Import QbS8 Qbr QaR.
Import QbC7 QbC6 Qcw.
Import Q8R QbCJ.
Import BBCall QbC9.
Import QbX.
Import QbY.
Import QavT QtL Qazl Qazm.
Import QiT.
Import QcR QlB.
Import Qh8.
Import Qha.
Import Qof QUp Qhi Qeg Qj0.
Import FrameIterationWork.
Import QTO Qf1.
Import QqB Qer Qvv Qa5.
Import Q6O.
Import Q5G.
Import QKQ QN1.
Import Qa8.
Import QhK Qb11 QcCm.
Import QbQZ QjQ.
Import Qacy.
Import QaMx QZE QBb.
Import Qyl Qcl QOH QQg Qbn Qaw QcF QbKS QjA Qfx Qbs Qdj QaI Qfp Qah Qai Qgf Qay QSD QWs.
Import Qdu QcK.
Import QcJ QbC QaT.
Import QUW QfD QkV Qxe Q1M QUs QbOe QbO Qazr.
Import QaX Qa3 Qa6 QIc Qaq.
Import Qhl ProtectedGlobal.
Import QbJ Qc2 QCY QaG QFK QbLX.
Import QpX SiteTracker.
Import QcCw Qbb Qat QbKw QSM QGV QaU Q6q Qaj QiQ QvH QaE Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qaa Qc4 QaN Qak QiG Qlf Q5a Qawf QaQ QaC QbS.
Import Qfi Qb4A QgI Qdr Qag Qaf Qac Q7V Qb4j Qau Qa7 Qae QJ QZ Qad QY Qab QQ QG QN QT QaP Qb4k.
Import Qb4l QkZ Qq9.
Import pan_commonProps.
Import Qay QcD Qat QcJ Qfq QaE Qiq QkZ.
Import QbC.
Import QbKw QUs QZA QTP.
Import QbOe Qazr QbN6.
Import Qq9 Qfi QjA QfD QcK Qb0l Qb3g QjQ QbS QaN.
Import ProtectedGlobal.
Import Qbb QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI QaC QaQ Q5a Qvm QWu.
Import QaT.
Import QSM Q1M Qxe Qnr Q7X Qaw QGV Qlf Qau Qa7 QbJB Qab QFK Qag Qcl QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ Qaf Qaq QY Qad Qac SiteTracker Qak Qae Qaa QZ.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QG Qah Qdu QpX Qaj QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qb7S.
Import Qa8 Q1M QSM QGV Qxe QCN QaE QeB Qaw Qay Qc4 Qat.
Import QqW QeN SiteTracker.
Import QUs QpX QbJf QZA QTP QaC QaT QcJ QbC QbS QWu Qau Qa7 Qlf Q7X QaN QfC QaMp QQ Qdu QaQ QjA QfD Qq9 Qfi QgI Qaa Qac Qah QWs Qab Qb0l Qak Qhl QaU QJ Qaf Qaq Qag Qcl QaP QN Qaj QT.
Import ProtectedGlobal.
Import Qao QZ QG Qke QcK QY Qad Qae QbN6.
Import HostMemory.
Import QbCs Qa5 Qgv QfC QqB.
Import QeN.
Import QiQ.
Import QmF Qom.
Import QjA QfD QgI QTP QGV QSM Qlf QaQ QjQ Qao.
Import Qdr QbC QaT QcJ Qau Qay Qat Qab Qa7 Qp8 Q47 Qb2u.
Import QWu QQm Q5a QcDC Qbb.
Import QGf ProtectedGlobal.
Import Q6q.
Import Q1M SiteTracker Qxe.
Import Qagm.
Import Qj3 QlB QbN6.
Import Qaa.
Import QbKO Qdj Qke QiY Qfx.
Import Qdu Qaj QaCl QhK QbJ QZ Qc4 QaI Qa8 QiT QT Qac QgU QaN Qag QaMp Qaw Qah QaP QQ QWs QcR Qai Qaqz Qaf Qgq Qaq QJ QY QN Qae QaU QG Qak Qad QbKQ.
Import Qao Q7y QaC QbS Qat QaT Qaa.
Import Qhl.
Import Qdu Qab QaU QQ QG Qaf Qac Qbs Qae QcF QaQ QN QT ProtectedGlobal QcK.
Import Qad QrT QDC QDB QJ QY Qaq Qag QZ Qak QiQ Qaj Qlf.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QbIW Qak.
Import Qhl Q6q Qaj QaU QcDN Qxe.
Import SiteTracker.
Import Qq9 Qfi QgI QbJf.
Import ProtectedGlobal.
Import QqB Qbb QaP Qau Qa7 Qlf QG QT QN QJ Qaf QY QQ Qao Qbs Qab QZ Qac Qad Qae Qaa.
Import Parameters.
Import Qgq QcF QER Qb4G QHn Qv4 Qbs Qb4k Qfi QaQ QaC Qat QbS Qac QgI QbKW QcDN QQ Qaf QT QN QZ QJ QG QY Qab QaN QaX QaE Qaa Qom QqB Qae.
Import Qiq QbJ Qdw QjQ.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul Qag CoreSites2 QaU Qad SiteTracker QiQ Qak Qaj QuG QjF Qc2 Qbn Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QbJ QDC.
Import QaU Q6q Qaq Qxe QG Qaw Qe3 QiY Qai Qc4 QT Qaa QaN QQ Qac Qab Qaf QJ QY Qae Qak Qad QN Qbs.
Import QbJf QcDK.
Import FunctionalExtensionality PropExtensionality.
Import QcDK.
Import Qdj QjA Qai QBb Qfp QaI QbJ Qao QbQZ Qfx QlB Qbb Qac QcD QgY Q6Z QbC QcJ QaC QSM.
Import Qaq Qaw Qah Qay QT Qag Qa8 QaE QQ Qaf QJ QY QN QG Qak Qad Qdw QcF QbS QaP QCN Qgf QeB QbN6.
Import QaT Qau Qbs Qae Qaa QZ Qab Qv4.
Import QcEg QcDn Q7z QcDd QcEh QcEi.
Open Scope N_scope.
  Theorem Yhn1 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhja(strlit "set_delegation")start(lower+1).
Proof.
intros D start U P p s child msg bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Rp Prep Ts Act Fr K Lp Sc Recip en V E site args Here.
intros s1 body ls rt r t1 At P1 Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(AtP:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(YeZb p)).
pose proof(path_mapped _ _ _ _ M AtP)as Mp.
pose proof(reached_trans _ _ _ _ _ _ AtP V)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men At)as Ms1.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms1)Fn Look)as Shape;subst body.
assert(Rcall:reached Ya0 en Ycy(set_locals ls(dec_clock s1))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eauto using called_run,bound_run. }
set(call:=set_locals ls(dec_clock s1))in*.
assert(Same:Yx call=Yx p)by exact(eq_trans(Yfz8 en call(proj1 Men)Rcall)E).
pose proof(path_mapped _ _ _ _ Men Rcall)as Mc.
assert(DomC:memaddrs call=memaddrs p)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be call=be p)by(rewrite(YHk _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)),(YHk _ _ _ _ AtP);reflexivity).
destruct Sc as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&Ix&B88&Pk&Cover&Opk&BsA&ArrF&Jp&StP&RdP&JbP).
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
pose proof(Yy2 p call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst Same)(f_equal snd Same)DomC BeC Own(conj S Ix))as ScanC.
assert(ActC:FLOOKUP(globals call)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd Same:globals call=globals p);exact Act).
assert(Rd:eval call Y9c=Some(ValWord msg)).
{ apply(Ye1 call child 112 msg ActC(Ycm call child 112 Mc Fr ltac:(lia)eq_refl)).
unfold Yj;rewrite(f_equal fst Same:memory call=memory p);exact K. }
pose proof(evaluate_clock _ _ _ _ Prep)as Tps.
assert(RecC:YsE call msg bs).
{ destruct(Recip bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns S)as(ptr&L&Hh&A&B).
exists ptr;unfold Yj in*;rewrite(f_equal fst Same:memory call=memory p);auto. }
assert(Kind:exists raised ret,r=YdK raised ret).
{ destruct r as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yfio call t1 raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc ScanC Own Rd RecC Run)as(written&second&stop2&head&last&te&ben&auths&count&r2&CutBody).
pose proof CutBody as(H&Base&Order&St&New&Sg&Fg&Site&Ev&Good&Clock&End&_&_&_&_&Wh&Sh&_).
assert(Pcall:Yu1 call bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child).
{ apply(YfoW s1 call _ _ _ _ _ _ _ _ _ _ _ _ _ Fr eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)P1). }
pose proof St as(hh&aa&Hh&Alh&Limh&_).
pose proof(Yhgo call head bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child written hh Pcall Fg H Hh Alh Limh Fr)as Phead.
assert(T1:clock s<=clock t1)by exact(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ V Rcall)Prep Run).
assert(Rhead:reached QG.entry_call start YgN head)by exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Ren Rcall)Site).
destruct(YfoJ call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written stop2 owns Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfoO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head stop2 Base(Yfg8 head written second stop2 Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
set(watch:=fun a:word 64=>a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w).
assert(Outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a).
{ pose proof(proj1 Pcall)as(hpR&_&_&_&HR&_&_&_&_&_&MsgR&TopR&_).
assert(Ew:hpR=written)by(pose proof H as Hc;unfold Yn in HR,Hc;rewrite HR in Hc;injection Hc as ->;reflexivity);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite Yo by(pose proof(w2n_lt written);lia);lia. }
destruct(YfuE input ctxt s0 k call D(reached_trans _ _ _ _ _ _ Ren Rcall))as(st&bsF&wsF&Vst&FromSt&Room&Sp&Keys).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(YkT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(BsW:w2n bs<=w2n written).
{ pose proof(proj1(proj1 ScanC))as(hw&_&_&_&Hw&_&_&W1&W2&W3&W4&W5&_).
pose proof(YmC _ hw written Hw H)as Ew;subst hw;lia. }
assert(Jcall:FLOOKUP(globals call)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd Same:globals call=globals p);exact Jp).
assert(Scall:storage_before call tx fence).
{ apply(YEh p call tx fence StP DomC);[rewrite(f_equal snd Same:globals call=globals p);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Same))]. }
pose proof JbP as LogArr.
pose proof(proj1(proj1 ScanC))as(hc9&os9&fs9&wr9&Hc9&Alc9&Limc9&BsTx9&TxF9&FM9&MF9&FH9&Gbs9&Gts9&_&_&_&_&_&Bounds9).
destruct(YBH input ctxt s0 k st Ycy call bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0&KL9&LT9&Jst9).
assert(KeepJ:forall key p0 u0,Y7r key ->reached YeB st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(Yaj _ _ All _ _ _ _(YJ _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK&CapacityK).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH9:w2n bs<=w2n Yy)by lia.
pose proof(YlJ bs BsH9)as KLo.
destruct(Yz5 start st M(Yab _ _ _ D)Vst)as(buf09&actual9&stop09& (Gj9&_&Cap9&_) &_).
assert(JNames:forall hs,lreach YgN head Yi2 hs ->forall p0 u,reached Yi2 hs p0 u ->YbC u log).
{ intros hs LexH p0 u R0.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ FromSt Site)(Yaa _ _ _ _ LexH))R0)as Full.
unfold YbC;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);repeat split;auto. }
pose proof(YmC _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(OwnKb:owns(YD bs)64).
{ apply Cover;unfold YS,Yai,YdC,Ybz,journal_output_regions,YLV,Yctu;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log YP).
{ apply Cover;unfold YS,Yai,YdC,Ybz,journal_output_regions,YLV,Yctu;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_&_&KW).
destruct(Bounds9 _ _ OwnLog)as(_&_&JWl).
assert(KHi:w2n(YD bs)+64<=w2n tx)by lia.
assert(KeyArr:w2n(YD bs)+64<=w2n arr+128)by lia.
assert(JLo:w2n bs+80<=w2n log)by lia.
pose proof LT9 as JHi;pose proof LogArr as JArr.
assert(Lay:opened_child_layout p child).
{ destruct(Yg35 start p(proj1 M)AtP)as(o0&ls0&rt0&child0&t0&m0&Ro&Enter0&Run0&Ep&_).
pose proof(evaluate_clock _ _ _ _ Prep)as Cp;change(clock s<=clock p)in Cp.
rewrite Ep in Cp;change(clock s<=clock t0)in Cp.
destruct(Y1K input ctxt s0 k o0 ls0 rt0 t0 child0 lower D U P Ro Enter0 Run0 ltac:(lia))as(_&Lay0).
pose proof Lay0 as(_&Ev0&_).
pose proof Act as Act0;unfold YE in Act0;rewrite Ep in Act0;change(FLOOKUP(globals t0)(strlit "ev")=Some(ValWord child))in Act0.
rewrite Ev0 in Act0;injection Act0 as E0;subst child0;rewrite Ep;exact Lay0. }
destruct(Ycv5 input ctxt s0 k st D Vst)as(bs0&nib&Gb&Gn&RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bsF).
{ pose proof(proj1(Keys YeB st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0. }
subst bs0.
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached YeB st p0 u ->FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(BsH:w2n bsF<=w2n Yy).
{ pose proof(proj1(Keys _ _(reached_trans _ _ _ _ _ _ FromSt Site)))as Kh.
pose proof(proj1(proj1 Sg))as(hq&os0&fs0&ws0&Hq&Alq&Limq&BsTx&TxF&FM&MF&FH&Gbs&_).
rewrite Gbs in Kh;injection Kh as Eb;rewrite<-Eb;lia. }
pose proof(path_mapped _ _ _ _ M Rhead)as Mh.
set(J:=fun u:state 64 HostMemory.HostMemory=>(YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG u msg) /\ YiQ u written second/\forall a,watch a ->memory u a=memory head a) /\ Yu1 u bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child/\storage_before u tx fence/\Yc6 u tx).
assert(SameJ:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->J x ->J y).
{ intros x y Mx Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:YZ x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Yhi0 _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns(fun _ _=>False)bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR Mx Pre ltac:(lia)Eq Dm Bm(conj Jx Rx))). }
assert(ActAll:forall q u,reached YgN head q u ->YE u child).
{ intros q u Rq;pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ call _ _(proj1 Mc)delegation_keeps_active(reached_trans _ _ _ _ _ _ Site Rq)))as G0.
unfold YE;rewrite G0;exact ActC. }
assert(Shead:storage_before head tx fence).
{ apply(YEh call head tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1(proj1 Sg))as(hH&_&_&_&_&_&_&_&_&_&_&_&_&GtsH&_);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rcall2:Yc6 call tx)by exact(YhjS p call tx RdP(f_equal fst Same)(f_equal snd Same)DomC BeC).
assert(Rhead2:Yc6 head tx).
{ pose proof Fg as(_&DomH&BeH& (hp0&top0&Hp0&Ht0&Le0) &KeepH).
pose proof(YmC _ hp0 written Hp0 H)as E0;subst hp0.
apply(YGi call head tx written top0 Rcall2 H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jhead:J head).
{ exact(conj(conj InitialLayout(conj Sg(conj(Yfg8 head written second stop2 Base Order St New)(fun _ _=>eq_refl))))(conj Phead(conj Shead Rhead2))). }
pose proof St as(hh0&aa0&Hh0&Alh0&Limh0&_).
assert(SubA:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
{ intros b len[A|(-> & ->)];[exact(Cover b len A)|exact Opk]. }
assert(Jlast:J last).
{ refine(YhhN head last r2 J(lower+1)Mh Ev Good ltac:(lia)SameJ _ Jhead).
intros s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2.
exact(YhjR input ctxt s0 k head en p call child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR st bsF wsF nib log hh0(lower+1)D Rhead Vst(reached_trans _ _ _ _ _ _ FromSt Site)Ren E Lay(reached_trans _ _ _ _ _ _ Rcall Site)(proj1 Mc)Site U P Room RoomN Sp BsH(fun p0 u0 R0=>conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0)))ActAll SubA Fr BsO TxO Own Pre BsA ArrF BsW ltac:(lia)OwnKb KLo KHi KeyArr KW OwnLog JLo JHi JArr JWl JNames Wh Sh ltac:(intros Ews;rewrite Ews in Order;lia)ltac:(lia)Hh0 ltac:(lia)Outside s2 o2 t2 Lex2 Run2 Flow2 Cut2 Js2). }
destruct Jlast as(_&Plast&_).
exact(YfoW last t1 _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal(@globals _ _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)End))Plast).
Qed.
End QcGi.
Module QcGj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr Qan Qai QQ QG QN QJ Qae QaT Qau Qay Qat Qab QU Qad QcQ QaP.
Import panLang.
Import QT.
Import QaN Qol ProtectedGlobal Qak QD1.
Import QHG QiG Qpl.
Import extra.
Import SiteTracker QbJ.
Import QIY QXx Qb2l QcF7 Qw9 QHG Qb2 QRL Qlf Qb3K QHf QaE QcFB Qdr Qan QaT Qau Qay QcQ QaP.
Import Qp8 QG QJ QN QT QU QQ Qai Qak QbX Qc0 Qcb Qae Qad Qab Qol QiG Qat QaN Qa4.
Import Parameters.
Import Qc0 Qak Qol QHG.
Import QRL Qat Qan Qae QG QJ Qa4 Qai QU QN QT QQ QIY Qlf Qb3K Qad QHf QhX QiG Qcb.
Import words.
Import asm.
Import QT QN QJ QbX QQ Qai Qc4 Qak QG.
Import alignment.
Import QVQ QaR QaX Q5u QHG Qol Qc0 Qa4 QaN Qak.
Import Qad Qae QN QT QU QQ QG QJ QaX QVQ QaR Qab Qw9 QiG QcGC Qro Qlf.
Import Qak Qol Qcb Qc0 Qai.
Import Qb3K QoT QQK QbX QcGP QcGR QcGQ QXx Qb3Y QcGS QHf QcGY QcFB QcGg QcGh.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylp bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbR first bo arr pl rows n bs ws ->Yehw start first bs pl rows n bo arr ->Yn0 start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yen YfA)init ->Ygp first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yag u ->evaluate(Yag,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygp first bo arr pl rows n bs ws u ->Ygp first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdM iter ->YzC iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yag pre ->inv pre ->evaluate(Qc0.fresh_tx_call,pre)=(None,mid) ->caller_path YeU Yee e(Ydm false)mid ->lower<=clock e ->caller_path Yl4 Ykh a Yee e ->caller_path Yl4 Ykh a(Ydm false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YU7 e) ->forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->YOR start sc bo arr pl rows n bs ws bo/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbW sc msg 152/\YbW sc msg 160).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(Yhmw input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End QcGj.
Module QtM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qb2 Qai5 QQ Qah QJ QN QT Qab Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk4.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qev Qb25 Qb2A Qb29 Qf4 Qf3 Qcb QXx.
Definition Yhn2 {F}(first:state 64 F)bs pl rows n bo arr ws:=exists rcs count logs logdata stable data,Ypa first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\ YT3 first(w2n data+128) /\w2n bo+88<=w2n rcs/\ w2n rcs+w2n count*16+16<=w2n logs/\w2n logs+24<=w2n logdata/\w2n logdata+128<=w2n arr/\ w2n arr+128<=w2n stable/\w2n stable+24<=w2n data/\ Ye4 first logs logdata 0 16/\Ye4 first stable data 0 16/\ Yeht first logs bs pl rows n bo arr(fun c=>c=ws).
Theorem Yhn3 input ctxt s0 k sys lower b first bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->Yl first=Yl b ->YbR first bo arr pl rows n bs ws ->Yhn2 first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yehj input ctxt s0 k sys lower D Sys Cut U P)as(b' &out&rcs&req&count&logs&logdata&stable&data&At' &_&Space&Size&Head&End&Stable&Data&Fields&Installed&Lw&Sw).
assert(b'=b)by(exact(Yfl start b' b(proj1 M)At' At));subst b'.
assert(F:Ypa first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(Ypa(Yl first)out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:YT3 first(w2n data+128)).
{ change(YT3(Yl first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:Ye4 first logs logdata 0 16).
{ change(Ye4(Yl first)logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:Ye4 first stable data 0 16).
{ change(Ye4(Yl first)stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_&_&F0) &_) &_).
rewrite(proj1 F)in Bo;injection Bo as<-.
destruct(F0 56 arr(or_introl eq_refl))as(_&_&Arr).
destruct(proj2(proj2(proj2 F))56 req ltac:(cbn;tauto))as(_&_&Req).
rewrite Req in Arr;injection Arr as<-.
destruct(Yehx input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)as(pub&rr&cnt&_&_&_&Bs&_&_&Miss).
destruct(proj1(proj2(proj2 F)))as(hp&H&Fit&Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(Yehv first hp bs pl rows n out req(fun c=>c=ws)logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity)ltac:(lia)L);try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End QtM.
Module QT9.
Import Base.
Import panSem.
Import QZ QOj Qab QKm.
Lemma Yhn4 {F}(s t:state 64 F)bs tx msg fence first:Yl t=Yl s ->YNx s bs tx msg fence first ->YNx t bs tx msg fence first.
Proof.
intros Frame(sender&regions&Cell&Query&Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>Yj z msg 16)Frame)Cell).
- exact(conj Query(YvA s t bs tx msg fence first regions Frame Tables)).
Qed.
End QT9.
Module QTW.
Import Base Classical.
Import words.
Import panSem.
Import Qbs QmW QZ Qaa.
Open Scope N_scope.
Definition YSs(msg te a:word 64):=a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.
Lemma Yhn5 {F}(s t:state 64 F)msg te:Yht s msg te -> (forall a,YSs msg te a ->memory t a=memory s a) ->Yht t msg te.
Proof.
intros(Cap&Gap&Link&Zero)Keep;split;[exact Cap|split;[exact Gap|split]];unfold Yj in*;rewrite Keep;auto;unfold YSs;auto.
Qed.
Lemma Yhn6 {F}(site route:state 64 F)ls msg te packet stop: (Yj site msg 24=Word(n2w 0) ->Yht site msg te) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yj route msg 24=Word(n2w 0) ->Yht route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold Yj in Zero;rewrite Older in Zero by(rewrite Yo by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_&Gap&_).
apply(Yhn5 site route msg te E);intros a[->|[->| ->]];apply Older;rewrite Yo by lia;lia.
Qed.
Lemma Yhn7 {F}(s:state 64 F)msg te a:Yht s msg te ->YSs msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros(Cap&Gap&_) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition Yhn8 {F}(s:state 64 F)msg te:=Yht s msg te/\Yj s msg 104=Word(n2w 0).
Lemma Yhn9 {F}(s t:state 64 F)msg te:Yhn8 s msg te -> (forall a,YSs msg te a ->memory t a=memory s a) ->Yhn8 t msg te.
Proof.
intros(E&Code)Keep;split;[exact(Yhn5 s t msg te E Keep)|].
unfold Yj;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Code.
Qed.
End QTW.
Module QPz.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qlf QGU Qdi Qcy Qau QbM Qae QZ Qaa QdZ Qar Qbs QaQ QjQ QbS QU.
Open Scope N_scope.
Definition YhnA {F}(s:state 64 F)bs tx msg fence first owns:=exists key(extra:word 64->N->Prop),Yj s msg 32=Word key/\ YZ s bs tx msg fence first(fun b len=>owns b len \/extra b len) /\ Yca 20(fun b len=>owns b len \/extra b len)key.
Theorem YhnB {F}(s t:state 64 F)bs tx msg fence first packet stop owns:88<=w2n msg ->YeiA s bs tx fence ->Yeiw s msg msg ->YaV s bs tx msg fence first owns ->table_heap_frame s t packet stop ->w2n packet+24<=w2n stop ->YhnA t bs tx msg fence first(Yai owns packet stop).
Proof.
intros Low(cold&added&Cb&Ct&Cready) (_&key&lo&hi&hp&warm&Cell&H&_&_&Lo&Size&End&Query&Cw&Separated)Tables Frame Growth.
destruct Tables as(h&os&fs&ws&P&Al&Max&Bl&Tx&Fence&After&Bound&Bs&Ts&B&T&W&Group&ND&Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
assert(Cold:os=cold).
{ apply(Yvp s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(Yvp s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(Yvp s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun(b:word 64)(len:N)=>b=lo/\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:YaV s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A);split;[exact R|].
intros b len d size[O|(-> & ->)]Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(Ydn s fence r d size(Cready r C)Seg);unfold YU;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len[O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as<-.
pose proof(Ycy4 s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia)BG TG Dom Byte Keep)as G.
set(final:=fun b len=>Yai owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold Yj in*;rewrite Keep;[exact Cell|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- split.
+apply(YdZ t bs tx msg fence first(Yai wide hp stop)final);[unfold final,Yai,wide;tauto|now apply YAe].
+destruct Query as(Fit&Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b&len&R&C);exists b,len;exact(conj(or_intror R)C)].
Qed.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QGw Qb4E Qli QJ QT QN Qbw Qxw.
Definition Y20 {F}(s:state 64 F)bs tx msg fence first owns:=Yeow s bs tx msg fence first owns/\ forall key,Ya s(strlit "addr")key ->Yj s msg 32=Word key.
Lemma YhnC {F}(s:state 64 F)bs tx msg fence first owns ls rt:code s=Yi ->Ya s(strlit "msg")msg ->YhnA s bs tx msg fence first owns ->QJ.entry_call s(strlit "account_deployable")YEi(Yh guestFn_account_deployable)ls rt ->Y20(set_locals ls(dec_clock s))bs tx msg fence first owns.
Proof.
intros C Msg(key&extra&Cell&Rows&Query)(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(w& -> &Local&_).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read; [injection Args as ->|discriminate Args].
destruct(YJJ s(strlit "msg")32 w Read)as(ptr&Named&Value).
unfold Ya in Msg,Named;rewrite Msg in Named;injection Named as<-;rewrite Cell in Value;injection Value as<-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as<-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h&os&fs&ws&Hp&Al&Max&_).
exact(YF7 s(set_locals ls(dec_clock s))bs tx msg fence first h h _ Rows Hp Hp Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)).
Qed.
Theorem YhnD {F}(site route:state 64 F)ls ptr bs tx msg fence first packet stop owns:code route=Yi ->owns bs 80 ->YeiA site bs tx fence ->YaV site bs tx msg fence first owns ->Yj site msg 24=Word ptr ->(ptr=n2w 0 ->Yeiw site msg msg) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->w2n packet+24<=w2n stop ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->forall loc rt,QJ.entry_call route(strlit "account_deployable")YEi(Yh guestFn_account_deployable)loc rt ->Y20(set_locals loc(dec_clock route))bs tx msg fence first(Yai owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold Yj in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite Yo by(pose proof(w2n_lt packet);lia);lia).
unfold Yj in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h&os&fs&ws&_&_&_&Bl&Tx&Mt&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits bs 80 Bs).
exact(YhnC route bs tx msg fence first _ loc rt C Named(YhnB site route bs tx msg fence first packet stop owns ltac:(lia)Cold(Key Eq)Tables SiteFrame Span)Enter).
Qed.
Import QER.
Import Qab Qaj.
Lemma YhnE {F}(s t:state 64 F)bs tx msg fence first owns:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YhnA s bs tx msg fence first owns ->YhnA t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key&extra&Field&Gr&Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h&os&fs&ws&H&A&Max&_).
exists key,extra;split;[unfold Yj;rewrite Mem;exact Field|split;[|exact Query]].
refine(YF7 s t bs tx msg fence first h h _ Gr H _ A(conj(N.le_refl _)Max)_ _ Dom Byte _).
- unfold Yn;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition YhnF {F}(s:state 64 F)bs tx msg fence first owns:=YvW s tx fence/\YhnA s bs tx msg fence first owns.
Lemma YhnG {F}(s t:state 64 F)bs tx msg fence first owns:Yl t=Yl s ->YhnF s bs tx msg fence first owns ->YhnF t bs tx msg fence first owns.
Proof.
intros E(S&K);split;[change(YvW(Yl t)tx fence);now rewrite E|].
exact(YhnE s t bs tx msg fence first owns(f_equal(@Yx F)E) (f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)K).
Qed.
Import QTW QmW.
Lemma YhnH {F}(site route:state 64 F)ls ptr msg te packet stop:Yj site msg 24=Word ptr ->(ptr=n2w 0 ->Yeiw site msg msg) -> (Yj site msg 24=Word(n2w 0) ->Yht site msg te) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yj route msg 24=Word(n2w 0) ->Yhn8 route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(Yhn6 site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->Yj route msg i=Yj site msg i).
{ intros i Bound;unfold Yj;apply(table_older_words _ _ _ _ Frame);rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End QPz.
Module QRW.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qlf QZ Qaa Qbs.
Open Scope N_scope.
Definition Yx9 {F}(s:state 64 F)msg:=forall key,Yj s msg 32=Word key ->aligned 3 key=true/\w2n msg+176<=w2n key.
Lemma YI0 {F}(s t:state 64 F)msg:Yj t msg 32=Yj s msg 32 ->Yx9 s msg ->Yx9 t msg.
Proof. intros Eq Before key At;apply Before;now rewrite<-Eq. Qed.
Lemma YhnI {F}(site route:state 64 F)ls ptr msg packet stop:Yj site msg 24=Word ptr ->(ptr=n2w 0 ->Yeiw site msg msg) ->table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->Yj route msg 24=Word(n2w 0) ->Yx9 route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->Yj route msg i=Yj site msg i).
{ intros i Bound;unfold Yj;apply(table_older_words _ _ _ _ Frame);rewrite Yo by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_&k&lo&hi&hp&warm&Cell&H&Al&Floor&_).
apply(YI0 site route msg(Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as<-;auto.
Qed.
End QRW.
Module QcGk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbRB QcW QJ QbD Qab Qbm QaG QQ QT QU Qac.
Open Scope N_scope.
Definition YhnJ:exp 64:=Var Local(strlit "child").
Definition YhnK:=match Yi8 with Seq(If g _ _)_=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition YhnL:=Yuo(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:Yi8=Seq(If YhnK(Dec(strlit "parent")One(Var Global(strlit "ev")) (Seq(set_ev YhnJ) (Dec(strlit "err")One(Const(n2w 0)) (Seq YEj(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return YhnJ))))))panLang.Skip) (Seq YhnL(panLang.Return YhnJ)).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi8 YEj.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition YhnM(before after:state 64 F->Prop)(p:prog 64):=forall s r t,reached root start p s ->before s ->evaluate(p,s)=(r,t) ->YaZ r ->after t.
Lemma scoped_seq A B C p q:YhnM A B p ->(forall s,B s ->C s) ->YhnM B C q ->YhnM A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as<- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl(A B C:state 64 F->Prop)k sh e q: (forall s v,A s ->eval s e=Some v ->B(set_var k v s)) -> (forall s t,Yl t=Yl s ->C s ->C t) ->YhnM B C q ->YhnM A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as<- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as<- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma YhnN A B g p q:YhnM A B p ->YhnM A B q ->YhnM A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as<- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E; [exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma YhnO(A B:state 64 F->Prop)e: (forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->YhnM A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[exact(Apply s v At Live V)|contradiction].
Qed.
Context(P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s/\Ya s(strlit "child")frame/\Ya s(strlit "msg")message.
Let active(s:state 64 F):=P s/\YE s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s/\Ya s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start YEj s ->active s ->Ya s(strlit "msg")message ->evaluate(YEj,s)=(r,t) ->YaZ r ->active t.
Hypothesis restore:Yea root start P YhnL.
Lemma return_child_keeps_P:Yea root start P(panLang.Return YhnJ).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _<-;match goal with|-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem YhnP:YhnM named P Yi8.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply YhnN.
- apply(scoped_decl named named P);[|exact same|].
+intros s v(Ps&Name&Msg)_;split;[exact(same s(set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold Ya in*;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
*apply YhnO;intros s v At(Ps&Name&Msg)E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold Ya in Name;rewrite Name in E;injection E as<-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold YE;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
*apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v((Ps&Ev) &Msg)_;split;[exact(conj(same s(set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold Ya;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At(A&Msg)E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply YhnO;intros s v At(Ps&_)_;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At(Ps&_)E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _<-;exact Ps.
Qed.
End Scope.
End QcGk.
Module QcGl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRB QcGk QD1 QaN QcW QdR Qfp Qdu Qaj Qab Qbf QQ QG Qac QJ Qao Qbs QN QT QU Qak QbJ QaI Q2g Qv4 Qkz Qli Qlf QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YhnQ:=Seq(Yuo(strlit "mark_account_created")[Var Local(strlit "target")]) (Seq(Yuo(strlit "increment_nonce")[Var Local(strlit "target")])Yfn).
Local Abbreviation clear:= (Yuo(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear YhnQ)).
Lemma YhnR {F} mark target(u s:state 64 F)key sh f args b:mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ child_run(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\ caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.
Lemma YhnS {F} mark target(u s:state 64 F)key sh e b:mark(Dec key sh e b)=false ->caller_path mark target u(Dec key sh e b)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.
Theorem YhnT {F}(en site:state 64 F)msg tx fence:mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->caller_path(YoR(strlit "process_message"))Yfn site creation_body en ->exists z,reached creation_body en YhnQ z/\ caller_path(YoR(strlit "process_message"))Yfn site YhnQ z/\ Yx z=Yx en/\memaddrs z=memaddrs en/\be z=be en/\ forall key,Yj en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=YoR(strlit "process_message"))in*.
destruct(YhnR mk Yfn site en(strlit "snapshot")One(strlit "state_snapshot") []target_decl eq_refl Path)as(p&ls&rt&value&mid& (vs&Args&Look&Tick) &Snap&Step&DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in*.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
rewrite(proj1 M)in Look.
pose proof(Yb2 10(strlit "state_snapshot")eq_refl vs p ls rt Look(set_locals ls(dec_clock en))mid _(proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D&_&B&_).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v/\One=shape_of v/\caller_path mk Yfn site(Seq clear YhnQ)(set_var(strlit "target")v d)).
{ exact(YhnS _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(YfC v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear YhnQ)caller)by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qlf.Ywq _ _ mk Yfn site _ _ caller Rc SeqPath eq_refl)as(z&Clear&Rest&Rz).
destruct(Y5Z caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YEh en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YRh(set_locals env(dec_clock caller))fin v Md(YemK _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1&_&B1&_).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YJJ d(strlit "msg")32 w Read)as(ptr&Named&ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as<-.
change(Yj mid msg 32=Word w)in ReadCell;unfold Yj in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yj en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as<-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcGl.
Module QcGm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QER Qb4G Qb3V Q2C QcF QaQ QjQ QjV QaC Qar Qa0 QaT Qau QbA Qaz Qez QaD Qb4E QT QQ Qab Qat QbS QZ Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem YhnU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->Yeow s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) -> (YvW s tx fence ->YvW t tx fence) /\reg t/\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M(Tables&Cat)(key&extra&Local&Group&Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h&old&fresh&warm&Hp&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(Ybo s tx _ fresh spec Tx Member)as(pre&stored&post&Rows& (Slot&_)).
change(evaluate(Seq(Yd5 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(Yd5 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid&Mark&Tail);apply YpX in Tail;subst t.
destruct(YlX s mid 56 "addr" tx(Yq stored)key(proj1 M)Ts Slot Local Mark)as(en&fin&value&Dst&K&V&Entry&E&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 56=Word(Yq stored)).
{ change(Yj(Yl en)tx 56=Word(Yq stored));rewrite Entry;exact(proj2 Slot). }
destruct(Yeon false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec(Yq stored)key(n2w 1)value wide(fun b len R=>or_introl(Base b len R))Me(Ygs s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr&Catalog) &Words).
split.
{ intro Old.
assert(Seed:YvW en tx fence).
{ change(YvW(Yl en)tx fence);now rewrite Entry. }
assert(G:YZ en bs tx msg fence first wide).
{ exact(proj1(Ygs s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->Yj fin tx off=Yj en tx off).
{ intros off Hi;unfold Yj;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0&os&fs&ws0&_&_&_&_&Fit&_).
unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
change(YvW(Yl mid)tx fence);rewrite Exit;split.
- exact(Yep0 en fin bs tx msg fence first wide false spec(Yq stored)key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj1 Seed) (Preserve 32 ltac:(lia))).
- exact(YemS en fin bs tx msg fence first wide false spec(Yq stored)key(n2w 1)value G Member ltac:(discriminate)Cell Me Dst K V E(proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(Ygs fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(YdZ fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End QcGm.
Module QcGn.
Import QZ Qlf.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcGl Qv4 QbRB QcGk QD1 QaN QjN QcW QdR QCX Qfp QaWZ QdF QSO Qdu QbD Qaj Qab QQ QG Qac QJ Qaf Qaq Qbm QFR QaU Qao QbK Qae Qad Qbs QN QT QU Qak QbJ QaI.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(YoR(strlit "process_message"))[strlit "msg"]creation_body=Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]Yi8).
Proof. reflexivity. Qed.
Lemma YhnV {F}(s:state 64 F)p ls rt msg:code s=Yi ->Ya s(strlit "msg")msg ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg.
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
Hypothesis same:forall s t,Yl t=Yl s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:Yil entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,YN q(strlit "state_restore")args ->YcQ root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,Ya entry(strlit "msg")msg ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->YN q(strlit "create_finish")args ->reached root entry q s ->P s ->QaG.YE s child ->YH child ->QJ.entry_call s(strlit "create_finish")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yah r ->P z.
Hypothesis placed:forall s t fr,reached root entry Ycl s ->evaluate(Ycl,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr.
Local Opaque evaluate Yi Yi8 YEj.
Lemma YhnW args:Yea root entry P(Yuo(strlit "state_restore")args).
Proof.
refine(Y1B root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore"))_ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[Yuo Ye9 local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(Yuo(strlit "increment_nonce")[Var Local(strlit "target")])Yfn).
Theorem YhnX msg tx fence(Q:state 64 F->Prop):Ya entry(strlit "msg")msg ->storage_before entry tx fence -> (forall s t,mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry ->(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuo(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t/\Q t) -> (forall s t,reached root entry(Yuo(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->evaluate(Yuo(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) -> (forall s ls rt fr mid,caller_path(YoR(strlit "process_message"))Yfn s root entry ->reached root entry Yfn s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->Ya(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->evaluate(Ycl,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(Yg9 _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s&end_&Path&At&Slots&Eval).
destruct(YhnT entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qlf.Ywq root entry _ Yfn s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute(move entry z M Data Dom Byte Initial))as(Pm&Key).
destruct(Qlf.Ywq root entry _ Yfn s _ Yfn marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3d.YUh _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(Ykm _ _ _ _ _ Path _ _ Eval)as(u&U&Close);rewrite Run in U;injection U as<-.
destruct(YRQ _ _ _ _ _ root entry s end_ v At Eval)as(vs&p&ls&rt&val&mid&last_&Args&Look&Inside&Child&InTail&Tail&End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)process_decl Look)as ->.
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr& ->).
pose proof(Y0d _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:Ya(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:Ya s(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in*.
assert(Name:Ya en(strlit "child")fr)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots(strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry YEj x ->P x/\QaG.YE x fr ->Ya x(strlit "msg")msg ->evaluate(YEj,x)=(r,out) ->YaZ r ->P out/\QaG.YE out fr).
{ apply Yg6D;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es[->| ->]Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> &Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg(YhnV u p ls0 rt0 msg(YJ _ _(proj1 M)_ _ Visit)Bound Enter0)Here Visit Previous Active(placed _ _ _ Inside Child)Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(YhnP root entry P fr msg M same ev_write Catch(YhnW[Var Local(strlit "snapshot")])en _ last_ InTail(conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End QcGn.
Module QcGo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QcF Qbs Qae QQ.
Open Scope N_scope.
  Theorem YhnY {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->YbB(set_global(strlit "ev")v s)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Yhp s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold Yn;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
Qed.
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
Import QbRB QU QcGn QcF QjV QBb QQ QJ Qab Qac QcK Qbs QT Qao QER QbEp.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YhnZ f:=forall en z v,reached body entry f en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YvW en tx fence ->evaluate(f,en)=(Some(panSem.Return v),z) ->reg z/\forall a,watch a ->memory z a=memory en a.
Definition Yhna:=forall en z v,reached body entry(Yh guestFn_get_account)en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YvW en tx fence ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),z) ->YvW z tx fence/\ reg z/\forall a,watch a ->memory z a=memory en a.
Definition Yhnb(Q:state 64 F->Prop):=let f:=Yh guestFn_modify_state_commit in forall en z v,reached body entry f en -> (forall key,Ya entry(strlit "addr")key ->Ya en(strlit "addr")key) ->reg en ->YvW en tx fence ->evaluate(f,en)=(Some(panSem.Return v),z) ->Q z/\reg z/\forall a,watch a ->memory z a=memory en a.
Theorem Yhnc(Q:state 64 F->Prop): (forall s t,Yl t=Yl s ->Q s ->Q t) ->mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->YvW entry tx fence ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yhna ->Yhnb Q ->Q last/\reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Ygs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(YfV1 entry last ret(fun s=>YvW s tx fence/\P s) (fun s=>Q s/\P s)M(conj Cold(conj Init(fun _ _=>eq_refl)))_ _ _ _ _ _ Run).
- intros s t E(C&R);split;[change(YvW(Yl t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E(Q0&Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg(C&R&W)Ev;destruct(Read en z v At Arg R C Ev)as(C0&Final&Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _(_& (Gr&_) &_);destruct Gr as(h&os&fs&ws0&Ptr&A&Max&_);exists h;auto.
- intros pre updated h top At(C&R&W)Frame Names.
split;[exact(YemW pre updated bs tx msg fence first owns h top(proj1 R)C Frame)|].
split;[refine(Yhp pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top(path_mapped _ _ _ _ M At)R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg(C&R&W)Ev;destruct(Commit en z v At Arg R C Ev)as(Qend&Final&Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.
End Nonce.
End QcGp.
Module QcGq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QcF QjQ QjV QaT Qau QT QN QQ Qab QU Qat QZ QER QPz Qkz QbRB QcGm Qbw QJ.
Import extra.
Import QcGp QJ QdZ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Definition Yhnd {F}(s:state 64 F)bs tx msg fence first owns:= (exists key,Ya s(strlit "target")key/\Yj s msg 32=Word key) /\ YhnA s bs tx msg fence first owns/\YvW s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition Yhne:=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in reached QcW.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Yca 20 wide key ->reg en wide ->YvW en tx fence ->Yhna en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\ YhnZ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(Yh guestFn_modify_state_commit).
Definition Yhnf(Q:state 64 F->Prop):=forall en fin v key(extra:word 64->N->Prop),let wide:=fun b len=>owns b len \/extra b len in reached QcW.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ya en(strlit "addr")key ->Yca 20 wide key ->reg en wide ->YvW en tx fence ->Yhna en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch/\ Yhnb en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem Yhng(s t:state 64 F)(Q:state 64 F->Prop): (forall u v,Yl v=Yl u ->Q u ->Q v) ->let call:=Yuo(strlit "increment_nonce")[Var Local(strlit "target")]in mapped s ->reached QcW.creation_body entry call s ->lower<=clock t ->Yhnd s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yhnf Q ->evaluate(call,s)=(None,t) ->Q t/\reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as<-.
destruct(Y5Z s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(Ygs s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcW.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read&Commit).
destruct(Yhnc en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ M Execute Ren Cold(or_introl Owned)Room Before Read Commit)as(Qend&Final&Keep).
pose proof(Ygs fin(set_locals(locals s)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
split;[exact(FrameQ fin(set_locals(locals s)fin)eq_refl Qend)|split];[exact(conj(YdZ _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.
Theorem Yhnh(s t:state 64 F):let call:=Yuo(strlit "increment_nonce")[Var Local(strlit "target")]in mapped s ->reached QcW.creation_body entry call s ->lower<=clock t ->Yhnd s bs tx msg fence first owns ->reg s owns ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yhne ->evaluate(call,s)=(None,t) ->reg t owns/\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(Yhng s t(fun _=>True) (fun _ _ _ _=>Logic.I)M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End QcGq.
Module QcGr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQq QbR6 QbRD QbRE QcGq QbRB QZ QU Qv4 QcGn QcF QjV QbK QBb QQ QG QcW Qae QJ Qaj Qab Qac QY QaW Qaq QcK QcGo Qbs QaU QT Qao Qad.
Open Scope N_scope.
Import Qb90.
Local Example finish_body:Yoy(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import QaN QdR QaI.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhni:=forall s ls rt child z,caller_path(YoR(strlit "process_message"))Yfn s creation_body entry ->reached creation_body entry Yfn s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycl ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycl,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition Yhnj:=forall q args s child ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args child ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yah r ->lower<=clock z ->reg call ->reg z/\forall a,watch a ->memory z a=memory call a.
Definition Yhnk:=Yhni/\Yhnj.
Definition Yhnl(call:state 64 F)ptr:=exists finish install last val,reached creation_body entry(Yh guestFn_create_finish)finish/\ reached(Yh guestFn_create_finish)finish YEI install/\ evaluate(YEI,install)=(Some(panSem.Return val),last) /\ reached YEI install(Yh guestFn_set_code)call/\ Yn install ptr/\Yf1E install call ptr/\Ya install(strlit "msg")msg/\ w2n msg+176<=w2n ptr/\forall a,watch a ->memory install a=memory entry a.
Definition Yhnm:=Yhnk/\ (forall site fin hp len value,reached creation_body entry(Yh guestFn_set_code)site ->Yhnl site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site ->reg fin/\forall a,watch a ->memory fin a=memory site a).
Theorem Yhnn last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->Yil entry(strlit "evm_empty") -> (forall s t fr,reached creation_body entry QaI.Ycl s ->evaluate(QaI.Ycl,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr) ->Ya entry(strlit "msg")msg ->storage_before entry tx fence -> (forall(s t:state 64 F),mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry -> (forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuo(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->Yhnd t bs tx msg fence first owns/\reg t/\forall a,watch a ->memory t a=memory s a) ->Yhne entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->Yhnm ->reg entry ->reg last/\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce((Process&Restore) &Install)Init.
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E(R&W);split;[exact(Ygs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s((G&_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I(R&W);split;[exact(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(YhnX entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>Yhnd s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s v Ms(R&W);split;[exact(YhnY s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At(R&W)Enter E Flow.
pose proof(YbI creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia) (Ygs s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt&Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YEJ _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in*.
pose proof(YbI creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+destruct(Yg6H P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)as(len&site&done_&Path&Narg&Small&MsgSlot&Act&ExecInit&Exec&Close).
apply Close;pose proof(reached_trans _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_/\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yg5x site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)Owned Room Before Narg Small _ Exec I(proj1 ExecInit)).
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
exact(Yg6M P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Rs&Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key&Rt&Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key(Rs&Old)Eval;pose proof(YaP _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Yhnh entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t(path_mapped _ _ _ _ M At)At ltac:(lia)Key Rs Owned Room Before Nonce Eval)as(Rt&Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name(R&W)Ev.
pose proof(YbI creation_body entry Yfn s(strlit "process_message") [Var Local(strlit "msg")]Ycl ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia) (Ygs s(set_locals ls(dec_clock s))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)W)as(Rt&Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End QcGr.
Module QcGs.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Qb4E Q7y QSP QjA QcF QT QG QQ QJ Qaf Qac Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r Qai Qd2 Qan Qg5 Qhu QY QU.
Import panProps.
Import Qb3p Qah QjQ.
Import finite_map.
Import string.
Import mlstring.
Import QbC QER Qb4G QdZ Qbs.
Import panLang.
Import Qgk QZH Qb3s Qdu.
Theorem creation_read_cold_return(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YWF body ->Ye9 Yl5(phrase_tree_check YUO Y9w 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->YvW en tx fence ->YvW mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybz;right;right;right;right;right;auto. }
refine(Yeoi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before body Checked(fun s=>YvW s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
refine(YemU s z bs tx msg fence first owns(proj1 Reg)Protect Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)_).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(Yep2 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Code.
refine(YemU x z bs tx msg fence first owns(proj1 Reg)Protect Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkD x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEA x z a v Code);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let body:=Yh guestFn_account_deployable in let registered:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yeog en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch ->registered en ->YvW en tx fence ->YvW mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return(Yh guestFn_account_deployable)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_introl eq_refl)deployable_body_checked).
Qed.
End QcGs.
Module QcGt.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Qb4E Q7y QjA QcF QT QG QQ QJ Qaf Qac Qar Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r Qb3q Qai Qd2 Qan Qg5 Qhu QY QU.
Import panProps.
Import Qb3p Qah QjQ.
Import finite_map.
Import string.
Import mlstring.
Import QER QcGs QdZ Qbs.
Import panLang.
Import Qgk QZH Qdu Qb3s.
Local Abbreviation getter:=(Yh guestFn_get_account).
Example nonce_getter_checked:Ye9 Yl5(phrase_tree_check YUO Y9w 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->reg en ->YvW en tx fence ->YvW mid tx fence/\reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))_ Init Cold).
split;[exact(Y9t getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YkD x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEA x z a v C);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcGt.
Module QcGu.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Qb4E Q7y QjA QcF QT QG QQ QJ Qaf Qac Qar Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r Qb3q Qai Qd2 Qan Qg5 Qhu QY QU.
Import panProps.
Import Qb3p Qah QjQ.
Import finite_map.
Import string.
Import mlstring.
Import QER QdZ Qbs.
Import panLang.
Import Qgk QZH Qdu Qb3s.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGt Q7y.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu Q7y.
Local Example pre_getter_checked:Ye9 Yl5(phrase_tree_check YUO Y9w 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Y9t body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror reader)Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YkD x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEA x z a v C);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem Yhno body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->reg en ->reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(Yeoi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun a W=>proj2(Range a W))body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True)mid val ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I)Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.
Theorem Yhnp input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->Ya en(strlit "addr")key ->Yca 20 owns key ->reg en ->reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof. apply(Yhno getter(or_introl eq_refl)). Qed.
End QcGu.
Module QcGv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcF QQ Qae QJ Qab Qbs QT Qad.
Open Scope N_scope.
Import QbAd Qb3k QbS QbW.
Import alignment.
Theorem Yhnq {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:let reg:=fun st extra=>YbB st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s hp ->Yn t top ->aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n Yy ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->reg t(Yai owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark&old&fresh&warm&Ptr&A&Max&_).
unfold Yn in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as<-.
  set(u:=set_memory(fun a=>if w2n a<? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(Yeni false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A(conj(N.le_refl _)Max)L F0 Ix(fun _ _=>eq_refl)eq_refl eq_refl _).
intros a Above End;change((if w2n a<? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(Y8u u t bs tx msg fence first hp top owns _ _(proj1 Iu)H T Al ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dom Byte _).
+intros b len[B|[-> ->]];[now left|right;lia].
+intros a End;change(memory t a=(if w2n a<? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(Yeni false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al ltac:(lia)L F0 Ix Names Dom Byte Mem)).
Qed.
End QcGv.
Module QcGw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbRE QcGq QbRB QU QcGn QcF QjV QBb QQ QG QcW Qae QJ Qab Qac QY QaW QcK Qbs QT Qao Qad.
Open Scope N_scope.
Import Qlf QcGr QcGv Q61 QJj Q28 Qan QjQ QbS.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(YbB s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Yhnr:=Yhnk entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch/\ forall call site fin hp ptr len value,reached creation_body entry(Yh guestFn_set_code)call ->Yhnl entry msg watch call ptr ->reached(Yh guestFn_set_code)call Yjc site ->Yn call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yac hp(n2w 32)in w2n hp+32<=w2n top ->Yn site top ->evaluate(Yjc,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yai owns hp top) ->reg fin(Yai owns hp top) /\forall a,watch a ->memory fin a=memory site a.
Theorem Yhns start:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 -> (forall a,watch a ->w2n YG<=w2n a/\w2n a+8<=w2n packet) ->Yhnr ->Yhnm entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches(Other&Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yfqh call fin hp len _ _ _ value Mc Ptr Max Len(Yfqk start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yac hp(n2w 32))in*.
assert(Group:reg site(Yai owns hp top)).
{ refine(Yhnq call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(Yl7 _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group)as((Gr&Cat) &Keep).
split.
- refine(Ygs last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(YdZ last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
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
Open Scope N_scope.
Import alignment.
Import Qat Qau Qfq Qae QaT Qa7 QT QJ QaP Qiq Qdr QcF QZG Qab QHZ QHn Qv4.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YRc s tx hp.
Import QbLf.
End QcGx.
Module QYW.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb0d QeP Qbf Qaj QT Qaf Qac QQ QN QJ Qab.
Local Abbreviation destroy:= (Yh guestFn_destroy_storage).
Local Abbreviation mark:= (Yh guestFn_htab_set).
Local Abbreviation make_key:= (Yh guestFn_sk_make).
Local Abbreviation del:= (Yh guestFn_jdel).
Local Opaque evaluate Yi guestAst arithmetic_reader Yh.
Theorem Yhnt {F}(en t:state 64 F)(P:state 64 F->Prop)ret:mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) -> (forall s z,Yl z=Yl s ->P s ->P z) -> (forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) -> (forall b u v value,(b=mark \/b=make_key \/b=del) ->reached destroy en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control&Mark&Make&Delete).
assert(Calls:Yx5 destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v(Yl v)eq_refl).
pose proof(Lift(Yl u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
exact(Same u v(path_mapped _ _ _ _ M Visit) (@Yb2 F 10 f Pure vs body ls sh Lookup u v _(YJ _ _(proj1 M)_ _ Visit)Eval)D B Iu).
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
exact(YNe destroy en P(proj1 M)(fun _=>false)destroy_callee Calls ltac:(intros p No;discriminate No)destroy Control en t _(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl Start)).
Qed.
End QYW.
Module QcGy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbk QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qbh Qau Qfq Qa0 Qa7 Qar.
Import alignment.
Import QcJ QbC QbA Qde QaC.
Import QrI Qoq QaL Qgg Qha ProtectedGlobal.
Import Qat QSs QaQ Qb8Z Qb8a Qb8b QG2 Qmk QrK.
Local Opaque Yi evaluate.
Import Qj2 Qok.
Theorem Yhnu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YZ s bs tx msg fence first owns ->Ym1 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) -> (ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaU s tx spec r ->Ybj s hp r ->YDS s r) ->YZ t bs tx msg fence first owns/\Ym1 t bs pl rows n bo arr tx log buf cell dir floor packet bytes/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(Yezu s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&Gap).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Ywf s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Ywf s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybo s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yq r))by(congruence).
destruct(Yezw s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp)ret M Dir(YeD2 _ _ _ _ _ _ _ Dir(N.le_refl _)) (Sep r I)I Name Ready Apart Live ArgR Run)as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YYM t hp(Yq r)(Yav r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd46 s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXt s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Yl6 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:Ydc t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd35 s t hp reg(old++pre)r post Group Unique Dom Byte(Ywu s t r hp ret Live(proj1 M)ArgR Run)New)). }
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ Old)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact GroupT|split].
*exact(Yezv s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
*exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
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
Import Qat Qau QbC Qa0 Qar Qfq Qae QaL QaC QaT Qa7 QU QQ QT QJ QZ QaP QbW QaE Qiq Qdr Qac Qab QjV Qb4H QHn QbS.
Import Qdw QbLg Qb8r QcGy Qb0T QcF Qbs QjQ.
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yhnv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped s ->(forall b len,base b len ->owns b len) ->YbC s log ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->Yf0m s dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->reg s ->evaluate(del,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YA b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg M Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Ali&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len B;apply Base;now left).
assert(Tables:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YdZ s bs tx msg fence first owns _ Cover(proj1 R))).
destruct(YeaT del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia)J Cap Tab Key(reached_root _ _)Run)as[Early|(en&last&v&At&Del&Frame&_&Arg&_&Fields&_&hp&top&H&Next&Al&Span&Bs&Txs&Acc&Ix&Dom&Byte&Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R(Base _ _(or_intror(conj eq_refl eq_refl)))Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
assert(Older:Yyc s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log YP)by(apply Cover;left;left;unfold Ybz;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm[<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(Yep4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(YfqG s en bs tx msg fence first owns h top spec dst log(proj1 R)H Next(proj1 Span)Own Spec Slot Linked Dom Byte Older)as Link.
destruct(Yhnu en last bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns spec dst v Cover(proj1 Ren)(proj2 Ren)Spec Mut Field(path_mapped _ _ _ _ M At)Arg Del)as(G&C&Words).
+intros _ h0 row H0((_&Sel) &_)Ready;exact(Link _ row H0 ltac:(congruence)Ready).
+split;[exact(Ygs last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_&_&Hi);destruct Cell;lia|exact Away].
Qed.
End QcGz.
Module Q3p.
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
Import Qau QbM Qa0 QeJ Qar Qfq Qae QaT Qa7 QQ QT QJ QZ QaP Qks Qeh Qbi QaQ Qiq Qdr Qbk QbA Qde Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq QQ Qab QJ Qar Qae.
Open Scope N_scope.
Import Qbi Qbk QbA Qde Qa0 Qa7 QaQ QpU QkZ QBq QVq QcF.
Theorem Yhnw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:mapped s ->YbB s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes -> (p=buf/\len=64 \/p=YD bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YbB t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX)Choice Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YA b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YAc s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcI parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcV t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Yp0 s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YCL s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaC s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YaC t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaC t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydn s hp index b k Ready S);lia. }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply Yls;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
Qed.
End Q3p.
Module QYO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb0c QbMN QcB QT QU QQ QN QJ QbS Qar Qac Q2C QhH Qay QaC QcF Qat QaT Qa0 Qct Qa7 QaP.
Open Scope N_scope.
Local Abbreviation destroy:= (Yh guestFn_destroy_storage).
Local Abbreviation mark:= (Yh guestFn_htab_set).
Lemma reached_mark_key {F}(en s:state 64 F)key:code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=dimword 64 ->reached destroy en mark s ->Ya s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0074.Qb0c.storage_clear_set_checked as(Decl&Parents&Root&Off&Mark&_).
destruct(Ygd ProofBatch0074.Qb0c.Yeap(fun _=>false)ProofBatch0074.Qb0c.is_set Decl Parents destroy en s mark M Root Off At Mark)as(p&u&Path&_& [No|(f&args&ls&rt&Tag&Called&Entry& ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(YfsN en u p args key ls rt M Buf Fit Path Called Entry).
Qed.
Theorem Yhnx {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let key:=YD bs in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->(forall b len,base b len ->owns b len) ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->reg t/\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply QhH.active_key_region).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&Bounds).
destruct(Bounds key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(Y2X en s tx(proj1 M)At Ts)as(dst&k&_&Cell&T&K&V).
pose proof(reached_mark_key en s key(proj1 M)Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(Yeon false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key(n2w 1)ret owns Cover(path_mapped _ _ _ _ M At)Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24[8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YA;rewrite(Yov key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End QYO.
Module QcH0.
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
Import Qat Qau Qa0 Qar Qfq Qae QaC QaT Qa7 QQ QT QJ QZ QaP QaE Qiq Qdr QbA QcF Qac Qab QjV QHZ QHn QbS Qaa.
Import panLang.
Import Q5v QEJ Qbs Qaa.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbLh Qb8r QNh Qdw QaW.
Open Scope N_scope.
Import QYW QcGz Q3p QYO QhH Qgf QT4 Qd8 Qbb.
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yhny {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in let key:=YD bs in mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YA b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) -> (forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->YbC en log ->YbV bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 -> (forall u v value tab,reached clear_storage en del u ->Yj u tx 32=Word tab ->reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->Yf0m u tab) ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch(J&Cap)Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QhH.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yo by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlJ;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len/\YA b len a).
{ intros a[W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold YA;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP))by(intros a[W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s/\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(Yhnt en t P ret Map Run _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s z E(R&W);split;[exact(Ygs s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte(R&W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval(R&W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ynz en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
destruct Kind as[->|[->| ->]].
+destruct(Yhnx en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YjL u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*exact(Yhnw u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End)))Low ltac:(lia)OwnKey G D B Cells).
*intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+destruct(YZf en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(unfold Yj;rewrite(W _(or_intror eq_refl));exact Slot).
assert(Names:YbC u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(Yhnv u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field(Links u v value tab At Field R Eval ltac:(lia))Tab Arg R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb&len&O&C);exact(eq_trans(Cells bb len a O C(Outside a Wa))(W a Wa))].
Qed.
End QcH0.
Module QcH1.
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
Import Qat Qau Qa0 Qar Qfq QaC QaT Qa7 QU QQ QN QT QJ QZ QaP QaQ Qiq Qdr QcF QER Qac Qab Qb4G QjV QHZ QHn QdZ QbS.
Import panLang.
Import Q5v QeP QEJ Qbs.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbLh Qb8r QNh QaW.
Open Scope N_scope.
Import QcGy Qb8s QjQ Qay4 Qab0 Qeg Qlf.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Local Abbreviation insert:=(Yh guestFn_htab_set).
Local Abbreviation del:=(Yh guestFn_htab_del).
Local Example undo_control:checked_frame_control Yd3e YeKM undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi guestAst Yh.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64) (owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yhnz(body:prog 64)(u:state 64 F):=exists spec tab,List.In spec tx_rows/\~List.In(record_offset spec)[8;24;40;56] /\ Yj u tx(record_offset spec)=Word tab/\Ya u(strlit "t")tab/\Yf0m u tab/\ (body=insert ->exists key value(wide:word64->N->Prop),Ya u(strlit "key")key/\Ya u(strlit "value")value/\ (forall b len,owns b len ->wide b len) /\YZ u bs tx msg fence first wide/\Yca(record_key_size spec)wide key).
Definition Yho0:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->Yhnz body u \/ (reg v/\forall a,watch a ->memory v a=memory u a).
Theorem Yho1 t ret:mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->Yho0 ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,Yl z=Yl s ->P s ->P z).
{ intros s z E(R&W);split;[exact(Ygs s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:Yx5 undo en P YeKM).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold YeKM in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L(Yh guestFn_htab_set);auto.
- lookup_merge_table_body L(Yh guestFn_htab_del);auto. }
destruct(Lift(Yl u)u eq_refl Iu)as(R&W).
apply(Lift v(Yl v)eq_refl).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv&Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec&tab&S&Mut&Slot&Tab&Links&Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key&value&wide&K&V&Inc&Group&Fit&Words).
destruct(Yf0p false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide(fun b len B=>Inc _ _(Base _ _ B))Mu(conj Group(proj2 R))S Mut Links Slot Fit Words Tab K V Ev)as(_& (Gw&C) &Cells).
split;[exact(conj(YdZ v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(Yhnu u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val(fun b len B=>Base _ _(or_introl B)) (proj1 R)(proj2 R)S Mut Slot Mu Tab Ev)as(G&C&Cells).
+intros _ h row H((_&Field) &_)Ready;exact(Links _ row H ltac:(congruence)Ready).
+split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b&len&O&FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,Yd3e p=true ->YGB undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift(Yl u)u eq_refl Iu)as(R&W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as<- <-;try exact Iu.
apply(Lift _(Yl _)eq_refl);split;[|exact W].
eapply Yhp with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift(Yl t)t eq_refl).
exact(YNe undo en P(proj1 M)Yd3e YeKM Calls Assign undo undo_control en t _(reached_root _ _)Run Logic.I(Lift en(Yl en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End QcH1.
Module QcH2.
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
Import QbRD QbRE QcGq QbRB QZ QU QcGn QcF QjV QBb QQ QG QcW Qae QJ Qab Qac QY QaW Qaq QcK Qbs QaU QT QN Qao Qad.
Open Scope N_scope.
Import Qlf QcGr QJj QjQ QbS.
Import alignment.
Import QZ7 QaT QcGw QbLy Qa0 Qb8r QbLh Qat Qdw QaE QdZ QaC Qar Qac QcH0 Qay Qce QcH1 Qade QdH QIo Qak.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(YbB s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Y67:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(Yh guestFn_state_restore).
Definition Yho2:=forall q args s ls rt rv z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args undo ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->Yho0 call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem Yho3:mapped entry -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n/\YA b n a) ->Yho2 ->forall q args s body ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reg call owns ->reg z owns/\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcN s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCK call z rv Eq Ev)as ->.
exact(conj(Ygs call(empty_locals call)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(Yho1 call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv Ms Base Room Covered(Replay q args s ls rt rv z At Here Enter Ev Time R Ne)R Ev Time).
Qed.
Definition Yho4(process:Prop):= (process/\Yho2) /\ forall call site hash ptr len,reached creation_body entry(Yh guestFn_set_code)call ->Yhnl entry msg watch call ptr ->reached(Yh guestFn_set_code)call Yjc site ->Yn call hash ->Ya site(strlit "h")hash ->aligned 3 hash ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yac hash(n2w 32)in let wide:=Yai owns hash top in w2n hash+32<=w2n top ->Yn site top -> (forall x fin v tab desc,reached Yjc site(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->reg x wide ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Yf0m x tab) /\ (forall x fin v key,reached Yjc site(Yh guestFn_modify_state_commit)x ->Ya x(strlit "addr")key ->Yca 20 wide key ->reg x wide ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin -> (forall u z value tab,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_jset)u ->Yj u tx 16=Word tab ->reg u wide ->evaluate(Yh guestFn_jset,u)=(Some(panSem.Return value),z) ->lower<=clock z ->Yf0m u tab) /\ (forall u z value,reached(Yh guestFn_modify_state_commit)x(Yh guestFn_destroy_storage)u ->reg u wide ->evaluate(Yh guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->lower<=clock z ->forall d last rv tab,reached(Yh guestFn_destroy_storage)u(Yh guestFn_jdel)d ->Yj d tx 32=Word tab ->reg d wide ->evaluate(Yh guestFn_jdel,d)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yf0m d tab)).
Definition Yho5:=Yho4(Yhni entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem Yho6:mapped entry -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbC entry log ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall a,watch a ->exists b n,owns b n/\YA b n a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) -> (forall(extra:word 64->N->Prop)x fin key v,(forall b n,owns b n ->extra b n) ->reached creation_body entry(Yh guestFn_get_account)x ->Ya x(strlit "addr")key ->Yca 20 extra key ->reg x extra ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->reg fin extra/\forall a,watch a ->memory fin a=memory x a) -> (forall u,reached creation_body entry(Yh guestFn_destroy_storage)u ->installed_key_address u) ->w2n(YD bs)+52<=w2n arr+128 -> (forall a,watch a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->watch(msg+n2w 32)%w ->(exists key,Yj entry msg 32=Word key/\Yca 20 owns key) ->Yho5 ->Yhnr entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg(key&AtEntry&OwnedKey) ((Process&Replay) &Writers);split.
{ split;[exact Process|].
exact(Yho3 M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=Yai owns hash top).
set(P:=fun x:state 64 F=>reg x wide/\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong&Account).
assert(Address:Ya call(strlit "addr")key).
{ destruct Origin as(finish&install&last&rv&_&_&_&_&_& (m&k&AtInstall&Address&Field) &Message&FloorMsg&Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as<-.
specialize(Field ltac:(rewrite Yo by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yj in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as<-;exact Address. }
assert(Query:Yca 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(Yfqd site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init(fun _ _=>eq_refl))).
- intros x y E(R&W);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys(R&W);split.
+refine(Yhp x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as<-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot(R&Prev)Run.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:Yf0m x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:Yca 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YZW hash top hash 32 Al(Yl7 _ _) (N.le_refl _)Fit a W). }
pose proof(Ymv creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
destruct(YfqH x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y67 tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y67;cbn[List.In];tauto)ltac:(unfold Y67;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)S Q Tab Key Val R Run)as(Rt&Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b&n&O&Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K(R&Prev)Run;pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:Ya x(strlit "addr")key)by(apply K;unfold Ya;rewrite Addr;exact Address).
assert(Keep:reg out wide/\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v(fun b n O=>or_introl O) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln&Clear).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(Ymv creation_body entry _ x log(proj1 M)ltac:(split;reflexivity)To J)as Names.
refine(Yhha x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW).
+intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Ymv creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)AtU J)as Ju.
refine(Yhny u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room _ Away Scratch Ju Geo Buf0 KeyEnd(Clear u z rv ClearAt Ru ClearRun ClearTime)Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Writers.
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
Import SourceSemantics Parameters.
Import QcGq QcF QZ Qv4 QQ QcW QdR QaN QJ Qaj Qab Qac Qbs QU Qae QbRB QT QcGl Qlf Qb3d.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem Yho7(s:state 64 F)(Q:state 64 F->Prop):mapped entry ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->caller_path(YoR(strlit "process_message"))Yfn s creation_body entry ->lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall x y,Yl y=Yl x ->Q x ->Q y) -> (forall(u z:state 64 F),mapped u ->Yx u=Yx entry ->memaddrs u=memaddrs entry ->be u=be entry -> (forall key,Yj entry msg 32=Word key ->Ya u(strlit "target")key) ->evaluate(Yuo(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->reg u ->Yhnd z bs tx msg fence first owns/\reg z) ->Yhnf entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(YhnT entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qlf.Ywq creation_body entry _ Yfn s _ _ z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(Yhp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked(path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute Rz)as(Key&Reg).
destruct(Qlf.Ywq creation_body entry _ Yfn s _ Yfn marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3d.YUh _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(Yhng entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch marked s Q Frame(path_mapped _ _ _ _ M AtMark)AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma Yho8(Q:state 64 F->Prop):Yhnf entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->Yhne entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read&Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End QcH3.
Module QcH4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qv4 QER QZG QcF QaQ QjQ QjV QaC Qar QaT Qau Qb4E QT QN QQ Qab QU Qat QbS QZ Qaa QPz Qkz QbRB QcGm Qbw Qxw QJ Qaj.
Import extra.
Open Scope N_scope.
Theorem Yho9 {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:let regular:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun u=>YbB u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->YhnA en bs tx msg fence first owns ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yuo(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) -> (YvW en tx fence ->YvW t tx fence) /\ (exists key,Ya t(strlit "target")key/\Yj t msg 32=Word key) /\YhnA t bs tx msg fence first owns/\reg t/\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(YhnE en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key&extra&Field&Gr&Operand).
assert(LocalKey:Ya s(strlit "target")key).
{ apply Named;unfold Yj in*;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(Y5Z s t _ _ Ev)as(pc&ls&sh&v&fin& (args&Actual&Lookup&Tick) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(call:=set_locals ls(dec_clock s))in*.
assert(Reg:reg call)by(exact(Ygs s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:YZ call bs tx msg fence first wide).
{ pose proof Gr as(h&os&fs&ws0&Ptr&A&Max&_).
exact(YF7 s call bs tx msg fence first h h _ Gr Ptr Ptr A(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:Yeow call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(YdZ call bs tx msg fence first wide(fun b len=>wide b len \/False)ltac:(intros b len[B|[]];exact B)Group).
- destruct Operand as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(YhnU call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v(fun b len O=>or_introl(Base b len O))M(conj Group(proj2 Reg))KR Execute)as(Account&Final&Keep).
set(out:=set_locals(locals s)fin).
pose proof(Ygs fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G&C).
pose proof Group as(h&os&fs&ws0&Ptr&_&_&_&_&Fm&Mf&_).
assert(FinalCell:Yj out msg 32=Word key).
{ unfold Yj;change(memory fin(msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(YvW fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(YvW s tx fence);destruct Old as(Storage&Row);split.
- apply(YEh en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(YWB en s tx fence Row Dom Byte);[unfold Yj;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(YdZ out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End QcH4.
Module QcH5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QbL Qfx QaG QaI QJ Qa5 FrameIterationWork Qap QaA QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qer Qcw Qkc QcF QjV Qbs Q6K Qb6N Qb6K Qb4g QrL.
Theorem YhoA {F}(s t:state 64 F)rv k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped s ->YBy s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->source_work YF driver s=Some k ->YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->k<=99+Yev9/\YbB t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\forall a,watch a ->memory x a=memory s a).
change(k<=99+Yev9/\P t).
apply(YevH s t rv k P M Ready Run Work).
- intros x y E(Rx&W);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root(Rx&W).
destruct(Yeqb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry&Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body(Re&W).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YE en ev)by(change(YE(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yup en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
destruct(Yeqt en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Me Ptr Owned Room Before Dom Byte Keys(fun p B=>Words p ltac:(lia))Re)as(Rz&Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End QcH5.
Module QcH6.
Import QN Qak QZ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Qb4E Q7y QjA QcF QT QG QQ QJ Qaf Qac Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r QcQ Qai Qd2 Qan QaQ QY Qaq QU Qad.
Import panProps.
Import Qah QjQ.
Import finite_map.
Import string.
Import mlstring.
Import QER QdZ Qbs.
Import panLang.
Import Qgk QZH Qdu Qb3s.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGt Q7y.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu Qdj QcGu Qb4E Q7y Qav Qk5 QaU Q1n QaT Qau QbA Qa0 Qbk Qhl Qdo QcK Q5W QbIe QcP QbKp.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root") |_=>false end.
Local Example pre_read_excludes_storage:forallb(YaG root_read_marker pre_member)(functions guestAst)=true/\ excludes_site root_read_marker pre_member pre_getter=true/\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhoB {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:YWF root ->mapped en ->reached root en site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in YZ call bs tx msg fence first owns ->scratchStart<=w2n a ->evaluate(body,call)=(r,z) ->Yah r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call(hp&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&Bs&Ts&Bl&Tx&W&Group&_)High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YbI root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Yeov root en call Source(proj1 M)Inside)as(field&holder&dst&key&Choice&Fields).
refine(Yd5R call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[YEK YV6]in Fields;destruct Fields as(G&_&Slot&_).
- rewrite Ts in G;injection G as<-.
destruct(Ybo call tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&it&post&Eq& (_&Field) &_).
change(Yj call tx 8=Word(Yq it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as<-.
destruct(Ybo call bs _ old YaJ Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre&it&post&Eq& (_&Field) &_).
change(Yj call bs 72=Word(Yq it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.
Local Example pre_read_plan:Ye9 Yl5(phrase_tree_check YUO Y9w 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower pre_getter en msg packet ->reached QG.entry_call start Ya0 depth ->reached Ya0 depth pre_getter en ->Yek cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yeoh en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(Yfo3 input ctxt s0 k x z v a D(reached_trans _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(YhoB en x z pre_getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_intror eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+pose proof(reached_trans _ _ _ _ _ _ Read Site)as Rw;destruct(Y48 depth x cap(YJ _ _(proj1 M)_ _ Depth)Order Rw)as(fp&sp&Fp&Sp&Lim).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&_).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ydy9 input ctxt s0 k x z v nib a h sp lower D(reached_trans _ _ _ _ _ _ Root Site)High Ptr Max Sp ltac:(lia)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;pose proof(proj1 Init)as(top&_&_&_&_&_&HMax&Bst&Txf&Fenc&Msf&E&_);lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaS _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
End QcH6.
Module QcH7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbIe QoB QiY QcP QlT Qke Qmw QZH QJ QN QT Qav QcQ QdX Qag Qk5.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Example getter_scratch_checker:excludes_site YD9 neutral getter=true/\check_live false getter=true/\Yq2 getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhoC {F}(en st:state 64 F)cap:code en=Yi ->Yek cap(globals en) ->reached getter en after_block_read st ->Yek cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(Yd9Y getter en st cap after_block_read YUO witness_outside_arena_writers C Stable Live Safe Order At eq_refl).
Qed.
Theorem YhoD {F}(en st:state 64 F)cap rv:code en=Yi ->Yek cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->Yek cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable&Live&Safe).
exact(Y0O getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition YhoE:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))YhoE.
Definition YhoF:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&keeps_key key getter_member getter)YhoF=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhoG {F}(en st:state 64 F)r key:code en=Yi ->List.In key YhoF ->evaluate(getter,en)=(r,st) ->FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _)getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed&Base).
exact(Yap key getter_member Closed(getter,en)C Base _ _ Run).
Qed.
End QcH7.
Module QcH8.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Q7y QjA QcF QT QG QQ QJ Qaf Qac Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r QcQ Qai Qd2 Qan QY QU Qad.
Import panProps.
Import Qah QjQ.
Import finite_map.
Import string.
Import mlstring.
Import QER QdZ Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGt Q7y.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu QcGu Q7y Qav Qk5 QaT Qau Qhl QcK Q5W QcP QbKp.
Import Parameters.
Import QcH6 QdD.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root") |_=>false end.
Local Example pre_read_excludes_storage:forallb(YaG root_read_marker pre_member)(functions guestAst)=true/\ excludes_site root_read_marker pre_member getter=true/\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qar1.
Theorem YhoH input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en -> (forall x,reached getter en after_block_read x ->Yek(w2n a)(globals x)) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yeoh en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(Yfo3 input ctxt s0 k x z v a D(reached_trans _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(YhoB en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+destruct(Order x Site)as(fp&sp&Fp&Sp&Range).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ydy9 input ctxt s0 k x z v nib a h sp lower D(reached_trans _ _ _ _ _ _ Root Site)High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaS _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
Theorem YhoI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start prologue parent ->reached prologue parent getter en ->Yek(w2n a)(globals parent) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(YhoH input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a D U P Nib Sponge Bl Arr Floor Origin(reached_trans _ _ _ _ _ _ Depth Read) (fun x At=>YdyA parent x(w2n a)(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth)Order(reached_trans _ _ _ _ _ _ Read At))High Run Time Room Sub Addr Operand Init).
Qed.
End QcH8.
Module Q3i.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Q7y QjA QcF QT QG QJ Qaf Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qai Qd2 Qan QU.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import QdZ Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGt Q7y.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu QcGu Q7y QaT Qau Qhl QcK QcP.
Import Parameters.
Import QcH6 QcH7 QcH8 QRV QkA Qcp QaG Qab Qao.
Theorem YhoJ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->YH ev ->w2n rec+104<=w2n ev ->Ya6 en ev rec ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ya6 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Ce.
pose proof St as(Ev&Cur&Empty&Stack).
pose proof Stack as(b&h&c&fp&top&_&_&_&_&_&_&_&Top&Fp&Lo&Ord&Hi).
assert(Ord0:Yek(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>YhoG en mid _ key Ce I Run).
split;[unfold YE in*;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w&E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(Yf95 en mid ev Stack).
+intros a Field;pose proof(proj2(YetK ev rec a Fr Gap Field))as Above.
assert(Order:Yek(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(YhoH input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>YhoC en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+destruct(YhoD en mid _ val Ce Ord0 Run)as(fp1&sp1&Fp1&Sp1&Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as<-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End Q3i.
Module QcH9.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Q7y QjA QcF QT QG QJ Qar Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qai Qd2 Qan QY QU.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import QdZ Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGt Q7y.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdu QcGu Q7y Qar QaT Qau Qhl QcK.
Import Parameters.
Import QcH6 QcH7 QcH8 Qab Qao.
Import Q3i RegisteredStackPhrase.
Theorem YhoK input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)root site:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower root site msg packet ->reached QG.entry_call start root site ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->forall en mid val key ev rec origin,reached root site getter en ->YH ev ->w2n rec+104<=w2n ev ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->Ya en(strlit "addr")key ->Yca 20 owns key ->let observed:=Yeqv origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed(R&St&W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Site))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At.
destruct(Yhnp input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1&W1).
pose proof(YhoJ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End QcH9.
Module QcHA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QG QSk Qx2 QbK QJ QQ FrameIterationWork QaI Qao QZ.
Import QaG Qab QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhoL input ctxt s0 k s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start preparation s ->YE s child ->Yj s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yd7M start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
pose proof(YeQ input ctxt s0 k _ _ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k _ _ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof(YeQ input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
destruct(YbV3 op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Em Ev Cur K Arg Run)as(fp&sp&fr&rec&base&_&_&_&Named&_&_&_&_&_&_&Height&_).
unfold YE in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Named in Active.
injection Active as<-;change(Yj(Yl s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End QcHA.
Module RegisteredDispatchFrame.
Import QaU Qbd Qwc Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb9 QcF Q6K QaF FrameIterationWork Qao QQ Qcp QrL Q9M Q9N QQC QwR Q9Y Qad Qae Qbs QY Qaq QaC QZ Qab.
Import Qb4d Qb4f QG QJ Qac QaQ QjV QaL QbW.
Open Scope N_scope.
Import Qb4g QKH Qfd QfK QeR Qaa Qbm Qaj.
Import RegisteredStackPhrase Qap QaA QEH QfX QadL QdO QaF QcX QzU.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64) (floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (Yeqv origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YhoM s t op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->observe z) ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=YaY s op)in*.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply registered_stack_frame with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz) &Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YX6 entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yup entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1 R)as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Yeqt z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Ptr Owned Room Before Dom Byte Keys(fun p B=>Wu p ltac:(lia))R)as(R1&W1).
eapply registered_stack_frame with(s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.
Module QcHB.
Import panLang.
Import QU QT QgM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF Q6K QaF FrameIterationWork Qao QQ Qbs QZ Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import RegisteredDispatchFrame QbTA QM4 QbFY Qacx Qbd QJ.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64) (floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (Yeqv origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem YhoN s t current target:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->eval s Yar=Some(ValWord(n2w 71)) ->w2n current+40<=scratchStart ->Yj s ev 112=Word current ->Yj s current 32=Word target -> (forall x u v,reached Yz s(Yh guestFn_get_account)x ->Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->observe s ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(Yix Yz s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=YaY s(n2w 71))in*.
eapply YhoM;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct YahU as(cost&Route).
pose proof(Yd8R Yz s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye1N en fin(n2w 71)YgDf(Yh guestFn_op_selfbalance)r observe(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch) (ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgDf(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached Yz s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(YfYn _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St&_);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros;eapply Yeqw;eassumption.
- eapply registered_stack_frame with(s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End QcHB.
Module QcHC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qb9 QcF QaF FrameIterationWork Qao QQ Qbs Qab.
Import Qb4d Qb4f QG QJ Qac.
Open Scope N_scope.
Theorem YhoO {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped initial ->reached QG.entry_call initial Yz a ->Yeqr initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x,watch x ->w2n pl<=w2n x/\w2n x+8<=w2n packet) ->eval a Yar=Some(ValWord(n2w 74)) ->Ycp a ->evaluate(Yz,a)=(None,b) ->YbB a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->YbB b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ (forall x,watch x ->memory b x=memory a x) /\Ycp b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch(ev&rec&Fr&Small&Gap&Stack)Call Reg.
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(Yeqs initial a b ev rec(w2n pl)M Site Words ltac:(lia)Fetch Fr Small Gap Stack Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
- refine(Yeqm a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl) (path_mapped _ _ _ _ M Site)Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L&Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End QcHC.
Module QcHD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QgB Qb5Z QW8 Q9k Q6K QQ Qab Qao.
Open Scope N_scope.
Theorem YhoP {F}(s t:state 64 F)exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)(watch:word 64->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->Yesn s ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(YxA,s)=(None,t) ->Yeqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before(ev&rec&Empty&Ev&Cur&Fr&Low&Gap)Err Call.
destruct(YdeX s t exn(proj1 M)Err Call)as(err&ls&u&rv&_&Arg&Body&End).
destruct(Yesw(set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys&Words).
refine(Yesx YxA s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal(@globals 64 F)End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(Words a Bound).
Qed.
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
Import QG QT QN QQ Qao QbL Qfx QaG QaI QJ QY Qa5 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qac FrameIterationWork Qaj.
Import Parameters.
Import QY Qer Qcw QaU Qkc QcF Qbs Qae QaW QbK Q9Z Q7S Q2i QQ3 Qco Qi0 Qpx Qnw QcK QOW Q6K Q9k Qac Qaq QbD Qbm.
Import QQp Q90 QbRF Q8d Q7Y QCh QdH.
Import extra.
Import Q91 Q8j.
Local Definition YhoQ f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match YAY f with finish_other=>YhoQ f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma YhoR f:finish_allow f=true ->YAY f=finish_other ->YhoQ f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change(match YAY f with finish_other=>YhoQ f|_=>true end=true)in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbB F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yeqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YhoS(root:prog 64)(start:state 64 F)lower:=forall q args s body ls rt r z,reached root start q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->step call z.
Definition YhoT(x call:state 64 F)parent:=exists child hp,Ya call(strlit "child")child/\w2n child+280<=w2n parent/\Yn call hp/\ YfBY x call bs tx msg dir hp parent owns watch.
Definition YhoU(x call z:state 64 F)f(args:list(exp 64))lower(r:option(result 64)) :=if bool_decide(f=strlit "set_retdata")then reg call ->exists ev,YE x ev/\YH ev/\ (args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->Yg5u bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)else if bool_decide(f=strlit "state_restore")then True else if bool_decide(f=strlit "create_finish")then reg call -> (exists child,YE call child/\YH child) /\ (forall ret,r=Some(panSem.Return ret) ->Yg6N call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YJn(memory call)child 168 264/\YJn(memory call)child 176 272) ->reg call ->Yg6P call bs tx dir msg fence first owns watch else if bool_decide(f=strlit "incorporate_child_on_success")then reg call ->exists parent,YE call parent/\YH parent/\ (~YetH call parent ->~YhoT x call parent ->YfBP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)else True.
Definition YhoV(en:state 64 F)lower:= (forall site f args x body ls rt r z,finish_allow f=true ->reached Qcw.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YAY f<>finish_free ->match YAY f with finish_other=>YhoU x call z f args lower r|_=>reg call ->YQh x f args end) /\ (forall de dv x r z,YebB(panLang.Store de dv)=true ->reached Qcw.finish_body en(panLang.Store de dv)x ->evaluate(panLang.Store de dv,x)=(r,z) ->YaZ r ->lower<=clock z ->reg x ->exists ev,YE x ev/\YH ev).
Theorem YhoW(initial en z:state 64 F)r lower:mapped initial ->reached QG.entry_call initial Qcw.finish_body en ->mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->YhoS Qcw.finish_body en lower ->YhoV en lower ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->step en z.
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
split;[refine(Yhp y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx&W);destruct(S Rx)as(Ry&Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qcw.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:Yea Qcw.finish_body en P Qcw.finish_body).
{ refine(YebG Qcw.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(Yesx _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(Yesx _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out(Time _ _ _ _ At E)(proj1(Get x Px)))as(ev&Ev&Fr).
destruct(YrK _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[YebB]in H;destruct(YjY de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YXw _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydgd _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YDs _ _ _ _ _ _ _ Write).
rewrite(Yd8s x de k ev dst Off Ev Dst);cbn;split;[apply(YqX ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YQh x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YAY f)eqn:Kind.
- left;unfold YQh;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- left;exact(Site ltac:(discriminate)R).
- right;specialize(Site ltac:(discriminate));unfold YhoU in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child&Active&Placed) &Publish).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(Yg6O(set_locals ls(dec_clock x))lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch y child o Mx Owned Room Before Active Placed Publish Body End(Time _ _ _ _ Inside Body)AtCall).
+destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(YhoR f Pick Kind)as Name;unfold YhoQ in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent&Active&Placed&Writes).
destruct(classic(YetH(set_locals ls(dec_clock x))parent))as[Empty|Nonempty].
- destruct(YcN x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(Yesx _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(proj1(YetI(set_locals ls(dec_clock x))y parent rv Mx Active Placed Empty Body))Body).
- assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(YhoT x(set_locals ls(dec_clock x))parent))as[Live|Remaining].
+destruct Live as(child&hp&Name&Gap&Ptr&Geometry).
destruct(YcN x y(strlit "incorporate_child_on_success")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
pose proof(YfBX initial x site args body ls rt M0(reached_trans _ _ _ _ _ _ Root At)Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(YfBZ x(set_locals ls(dec_clock x))bs tx msg dir hp parent owns watch y child rv pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name Ptr Ptr Geometry Present Body)as(Post&Words&Capacity);exact(conj Post Words).
+exact(YfBL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter(YfBQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach(Writes Nonempty Remaining))Body End(Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(YcN x y(strlit "rollback_child_access")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(Yesx _(set_locals ls(dec_clock x))y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(Yet8(set_locals ls(dec_clock x))y child rv Mx Ch Ac St Body)Body).
*intros AtCall;exact(Yg6Q(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch y rv Mx(Site Different AtCall)Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev&Active&Placed&Reuse).
refine(Yg5w bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y args body ls rt o ev Mx Owned Room Before Active Placed(YrK _ _ _ _ _ At EmptyAtEntry)Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(Qari.Ye2B x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg5v bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Yesx body(set_locals ls(dec_clock x))y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before(Yet1 x y f args body ls rt o Mx(YrK _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl)))Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End QcHE.
Module QcHF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb5Z Q9k Q6K QjV QcF QaF FrameIterationWork Qbd Qap QaA QfX QJ Qab QaU Qao QQ QU.
Open Scope N_scope.
Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbB F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(Yeqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition YhoX(s:state 64 F)(byte:word 8)lower:=let entry:=YaY s(w2w byte)in forall steps leaf,Yf6(w2w byte)dispatcher=Some(steps,Some leaf) ->forall res z,evaluate(leaf,entry)=(res,z) ->Yah res ->lower<=clock z ->reg entry ->reg z/\(forall a,watch a ->memory z a=memory entry a) /\ (forall exn,res=Some(Exception(strlit "EvmErr")exn) ->Yesn z).
Theorem YhoY(s t:state 64 F)(byte:word 8)lower:eval s Yar=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->YhoX s byte lower ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=YaY s(w2w byte))in*.
assert(In:List.In(N.to_nat(w2n byte))YAJ)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaEZ in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(Yf6(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(Yly _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
assert(Re:reg en)by exact(Ygs s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(w2w byte)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End&Words&_).
split;[exact(Ygs z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz&Words&Layout).
destruct(Layout exn eq_refl)as(ev&rec&Empty&Ev&Cur&Fr&Low&Gap).
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(e:=set_locals ls(dec_clock caught))in*.
pose proof(Yesw e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(Ygs z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(Yesx _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru&Older).
split;[exact(Ygs u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End QcHF.
Module QcHG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgB Qge QdQ Ql3 QaZ FrameIterationWork QU QaI Qn6 QT QN Qer QNM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybq,s)=(None,t) ->exists ep,evaluate(QdQ.epilogue_call,s)=(None,ep) /\ (evaluate(YoN,ep)=(None,t) \/ (eval ep YlE=Some(ValWord(n2w 0)) /\evaluate(Yf8,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If YzZ YHO panLang.Skip,s)=(None,t))in Run.
assert(On:eval s YzZ=Some(ValWord(n2w 1)))by(cbn[YzZ Ybq YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(Ya1 _ _ _ _ Run)as(x&Skip&Tail);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya1 _ _ _ _ Tail)as(ep&Epi&Choose);exists ep;split;[exact Epi|].
unfold YWy in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep YlE)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End QcHG.
Module QjK.
Import RegisteredStackPhrase QcHB QdZ.
Import QcHC Qb4f Qnh Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QbL QZ Qfx QaG QaI QJ QY Qa5 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao Qac FrameIterationWork Qaj.
Import Parameters.
Import QJ3 QdQ QY QgB Ql3 Qge Qer QNM Qn6 Qcw QaU Qkc QcF QjV Qbs QaW Q6K QcHD QcHE QcHF Qb9 Qb4g QpW Qb9D Q2i QbK.
Lemma YhoZ {F}(s:state 64 F):Ya s(strlit "done")(n2w 1) ->reached Ybq s QdQ.epilogue_call s.
Proof.
intros Done.
assert(On:eval s YzZ=Some(ValWord(n2w 1)))by(cbn[YzZ Ybq YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybq s YHO s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If YzZ YHO panLang.Skip)s YHO s);exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import QcHG.
Lemma done_finish_branches {F}(s t:state 64 F):Ya s(strlit "done")(n2w 1) ->evaluate(Ybq,s)=(None,t) ->exists ep,evaluate(QdQ.epilogue_call,s)=(None,ep) /\ (evaluate(YoN,ep)=(None,t) \/ (eval ep YlE=Some(ValWord(n2w 0)) /\evaluate(Yf8,ep)=(None,t))).
Proof. apply QcHG.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@YbB F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:= (Yeqa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition Yhoa(s:state 64 F)lower:= (forall en res z,reached Ybq s Qcw.finish_body en ->Yah res ->evaluate(Qcw.finish_body,en)=(res,z) ->lower<=clock z ->YhoV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\ (forall h last exn,reached Ybq s YxA h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->evaluate(YxA,h)=(None,last) ->lower<=clock last ->reg h ->Yesz h).
Definition Ynu(a:state 64 F):=forall ev,YE a ev ->exists current target,w2n current+40<=scratchStart/\Yj a ev 112=Word current/\ Yj a current 32=Word target/\Yca 20 owns target.
Definition Yhob(s:state 64 F)lower:=forall en mid val key ev rec origin,reached driver s(Yh guestFn_get_account)en ->YH ev ->w2n rec+104<=w2n ev ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->Ya en(strlit "addr")key ->Yca 20 owns key ->let observed:=Yeqv origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in observed en ->observed mid.
Definition Yhoc(s:state 64 F)lower:= (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->evaluate(Yf8,ep)=(None,b) ->reg a ->Ycp a ->Yhoa a lower/\ (Ya b(strlit "go")(n2w 0) \/Ycp b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b -> ~Ye5 a op ->w2n op<>74 ->(w2n op=71 ->~Ynu a) ->Yx a<>Yx s ->(forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\ (Ybk a ev 16=0 ->w2n op=71)) ->reg a ->Ycp a ->YhoX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower/\Ycp b).
Theorem Yhod(initial s t:state 64 F)rv lower:mapped initial ->reached QG.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yeqr initial(w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall a,watch a ->w2n pl<=w2n a) ->Yhob s lower ->Ynu s ->(forall ev,YE s ev ->Ybk s ev 16=0) ->Ycp s ->YhoS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->Yhoc s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore(Finish&Dispatch)Init.
set(G:=fun u:state 64 F=>reg u/\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step(R&W);destruct(Step R)as(End&Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(YeqZ s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E(R&W);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x(((hp&os&fs&warm&H&Al&Max&_) &_) &_);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(Yequ x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch(path_mapped _ _ _ _ M At)H Owned Room Before Ex Keys Words).
- intros a b At Done E Time(Ga&Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y/\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(Yf1w a ep Q lower(proj1 Ma)_ _ Epi TimeEp(conj Ra(fun _ _=>eq_refl))).
+intros x y Same(Rx&W);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+intros q args x body ls rt v z Visit Here Enter call Eval Tz(Rc&W).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _(YhoZ a Done)Visit))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Rc)as(Rz&Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep&Epi& [Exit|(Kind&Arm)]).
{ split;[|left;exact(YbMN ep b Exit)].
apply(Pass ep b(Yeqb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ep b(YI _ _ _ _ Epi Ma)Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm(proj1 Ga)Sa)as((Child&Handler) &Next).
assert(EmptyA:empty_word a)by(destruct Sa as(ev&rec&Fr&Low&Gap&Ev&Cur&Empty&_);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(Yeqd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time(conj(fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(YhoW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial en z r lower M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (YrK _ _ _ _ _ Here EmptyA)Owned Room Before(fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ)Body Flow TimeZ).
- intros h last exn Here Err Call TimeH Rh.
exact(YhoP h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch(path_mapped _ _ _ _ Ma Here)Owned Room Before(Yet0 h(YrK _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh))Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time(Ga&Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(YhoO initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M0(reached_trans _ _ _ _ _ _ Root At)Blob Prefix Owned PlLow Floor Arr(fun x X=>conj(WatchLow x X)(Before x X))Fetch Sa E(proj1 Ga))as(Rb&W&Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71/\Ynu a))as[(Byte&Identified)|Missing].
{ destruct Sa as(ev&rec&Fr&Small&Gap&St).
destruct(Identified ev(proj1 St))as(current&target&Fit&Link&Field&Query).
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(YhoN a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a b current target(path_mapped _ _ _ _ M At)Fr Small Gap Owned Room Before Fetch Fit Link Field(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a(reached_trans _ _ _ _ _ _ At Here)Fr Gap Body ltac:(pose proof(YaP _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T))Addr Query Obs) (conj(proj1 Ga)(conj St(fun _ _=>eq_refl)))E)as(Rb&Sb&W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(YeqX a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:Yx a<>Yx s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YE a ev ->YE s ev)by(unfold YE;now rewrite Gl).
destruct Sa as(ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybk,Yj;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yj in*;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto)Changed Operands(proj1 Ga)Sa)as(Leaf&Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(YhoY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a b op lower Fetch(path_mapped _ _ _ _ M At)Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End QjK.
Module QcHH.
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
Import QcF Qaj QbMi Qab QaW QcK QJ Qaf QfH QdH Qak Qac Qae Qad.
Import panProps.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Example Yhoe:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\YeV(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yhof {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(watch:word 64->Prop) (Q:state 64 F->Prop)lower ret:let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg u ->Q u ->reg v/\Q v/\forall a,watch a ->memory v a=memory u a) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\Q t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x/\Q x/\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y/\P y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy).
{ intros x(y&My& ((Group&_) &_) &Data&_);destruct Group as(h&os&fs&ws0&Ptr&Al&Max&_).
exists h;split;[unfold Yn;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu(Ru&Qu&Words)Frame High Names Ix;split;[exact(Yhp u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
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
apply(Extract t);refine(YftP en t R ret M(Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl))))Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y _ args body ls rt r C(proj2 Yhoe)Enter Body Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 Yhoe)L)as ->.
exact(Act getter _ y value(or_introl eq_refl)(YbI _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End QcHH.
Module QcHI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QT QU QQ Qac QdD Q5F Qaq QJ QN.
Import Qzj Qp6.
Local Opaque evaluate Yi.
Local Example prologue_move_decl:exists amount,FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)], (Yh guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Local Lemma Yhog {F}(s:state 64 F)msg off value:Ya s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(Ybh _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.
Theorem Yhoh {F}(p x:state 64 F)q args body ls rt ev msg from dst:mapped p ->reached prologue p q x ->YN q(strlit "move_ether")args ->FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->Yj p ev 112=Word msg ->Yj p msg 16=Word from ->Yj p msg 32=Word dst ->entry_call x(strlit "move_ether")args body ls rt ->body=Yh guestFn_move_ether/\Ya(set_locals ls(dec_clock x))(strlit "sender")from/\ Ya(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YdaS p x q _ msg(proj1 M)At Here(YYD _ _ _ Ev Dom Link))as Named.
pose proof(YdaN p x q args(proj1 M)At Here)as Eq;subst args.
destruct prologue_move_decl as(amount&Decl).
destruct(Yds x _ _ _ _ _ _ _ _ 0%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w&_&S&_).
destruct(Yds x _ _ _ _ _ _ _ _ 1%nat _ _(proj1 Mx)Enter Decl eq_refl eq_refl)as(w' &_&T&_).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(Y33 p x q _ body ls rt ev msg from dst M At Here Ev Dom Link ltac:(rewrite D;exact(Yhog x msg 16 w Named S))Src ltac:(rewrite D;exact(Yhog x msg 32 w' Named T))Dst Enter)as(B&_&H).
exact(conj B H).
Qed.
End QcHI.
Module QcHJ.
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Qb4E Q7y QSP QjA QcF QT QG QQ QJ Qaf Qac Qae Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3r Qai Qd2 Qan QaQ Qg5 Qhu QY QU.
Import panProps.
Import Qb3p Qah QjQ.
Import finite_map.
Import string.
Import mlstring.
Import QbC QER Qb4G QdZ Qv4 Qbs.
Import panLang.
Import Qgk QZH Qb3s Qdu Qb4F Q5v QZG Qau Qa7.
Local Opaque evaluate Yi guestAst.
Lemma YVN {F}(s t:state 64 F)bs tx msg fence first owns h:YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s h ->commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->storage_before t tx fence/\YRc t tx h.
Proof.
intros R Low Ptr(Storage&bound&Hb&Acct)Dom Byte Ts Keep.
pose proof R as(h0&os&fs&ws&H&_&_&Bt&Tf&Fm&Mf&First&_).
unfold Yn in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
split.
- refine(YEh s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(Yeoz s t bs tx msg fence first owns h R Low ltac:(lia)Acct Dom Byte Keep).
Qed.
Lemma Yhoi {F}(s:state 64 F)tx h top:YRc s tx h ->w2n h<=w2n top ->YRc s tx top.
Proof.
intros(r&Slot&L&Wd&Wide&Live)Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(Yf3 s s h top _ _ _(table_lanes r)_ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YP8 {F}(s z:state 64 F)bs tx msg fence first owns h top:YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(YVN s z bs tx msg fence first owns h R Protect(table_heap_before _ _ _ _ Frame)Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame) (fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0&Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(Yhoi z tx h top Acct(proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.
Theorem regular_account_read(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YWF body ->Ye9 Yl5(phrase_tree_check YUO Y9w 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) ->Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold Ybz;right;right;right;right;right;auto. }
refine(Yeoi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before body Checked(fun s=>commit_rows s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(YP8 s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R(S&h&Ptr&A).
destruct(Yep1 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YPX z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YRc z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YPX z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YVN x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkD x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YEA x z a v Code);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcHJ.
Module QcHK.
Import QbC.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Q7y QjA QcF QT QG QQ QJ Qac Qar Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import Qai Qd2 Qan QY QU.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import QdZ Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGt Q7y QcHJ QNh Q5v QcGu QcHH QZ7 QcH0 Q2A QEJ QbMY Qdw QaE QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Opaque evaluate Yi guestAst.
Theorem Yhoj input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop) (high:word64->Prop)en t ret sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower move en msg packet ->reached QG.entry_call start move en ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len/\YA b len a) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yca 20 owns sender ->Yca 20 owns recipient -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbC en log ->YbV bs tx log bo arr floor -> (forall a,high a ->scratchStart<=w2n a) -> (forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->Ya u(strlit "addr")key ->Yca 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->forall a,high a ->memory v a=memory u a) ->commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\(commit_rows t tx fence/\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(Ynz en u move b(or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->YbC u log).
{ intros b u At;destruct Names as(A&B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold Ybz;right;right;right;right;right;auto).
refine(Yhof en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch(fun s=>commit_rows s tx fence/\forall a,high a ->memory s a=memory en a)lower ret ltac:(intros s z h top _ R Frame Upper(C&W);split;[exact(YP8 s z bs tx msg fence first owns h top(proj1 R)Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])Me(conj InitialRows(fun _ _=>eq_refl))Init(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))_ Run Cut).
intros b u v value[->| ->]At Body Time Reg(Rows&Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex&C&N&Hp&Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct(YPS en u sender recipient(proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand).
pose proof(registered_account_read_updates getter(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root At)Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl O(reached_trans _ _ _ _ _ _ Root At)Body Time Room(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))Updates Reg Rows)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,Ya u(strlit "addr")key/\Yca 20 owns key).
{ destruct(YL7 en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key&Addr&Operand);destruct Geo as(BL&LB&BA&AT&AF);destruct(J _ u At)as(Ju&Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&Bt&Tf&Fm&Mf&End&_).
change(w2n h<=scratchStart)in Max;lia. }
destruct(Yfq8 u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value(path_mapped _ _ _ _ Me At)Addr Operand Sub Room(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)ltac:(intros a[W|A];[exact(Away a W)|pose proof(High a A);lia])BL ltac:(lia)ltac:(lia)ltac:(lia)Ju Cap Reg Rows Body)as(Next&End&W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End QcHK.
Module QcHL.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QiY Qhg QT Qav QaV QcB QQ QaI QfT Qai Qcj Qab Qaq QJ Qc7 Qcf QN QG Qlq Qas.
Open Scope N_scope.
Local Abbreviation Yia:= (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue") |_=>false end.
Local Definition startup_call_mark p:=Yb5v(strlit "frame_start")p.
Definition Yhok(p:prog 64) :=match p with|Seq a(panLang.Return(Const w))=>Yb5v(strlit "frame_start")a&&bool_decide(w=n2w 0) |_=>false end.
Local Definition startup_tail_mark p:=Yb5y p||Yhok p.
Local Example startup_origins_checked:YAK startup_body_mark Ymm startup_name/\ YAK startup_call_mark startup_tail_mark Ymm/\ excludes_site(Yij startup_body_mark Ymm)(fun _=>true)QG.entry_call=true/\ excludes_site(Yij startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\ startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:List.forallb startup_call_mark(YeI invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark Yia=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:Yhok p=true ->p=Qhg.YYR.
Proof.
unfold Yhok;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb5z in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.
Local Opaque Yi evaluate.
Theorem Yhol {F}(start entry:state 64 F):code start=Yi ->reached QG.entry_call start Yia entry ->exists caller,Yl entry=Yl caller/\ (reached QG.entry_call start Yce caller \/reached QG.entry_call start Qhg.YYR caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Ygd _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]); [discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc3 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb5z in Exact.
change(p=start_call)in Exact;subst p.
destruct(Ygd _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb62 in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call YpA)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qhg.YYR in InTail.
inversion InTail;subst;exact Path.
Qed.
Local Example startup_arena_observed:forallb(YaG startup_body_mark YmP)(functions guestAst)=true/\ forallb(YaG startup_body_mark YjP)(functions guestAst)=true/\ excludes_site startup_body_mark YjP Ygu=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yhom {F}(start entry:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yia entry ->lower<=clock entry ->Y7 entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A&I&M).
exact(Yld startup_body_mark start entry Yia lower A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End QcHL.
Module QcHM.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qch QdX QJ QN SiteTracker.
Open Scope N_scope.
Local Definition mentions mark p:=List.existsb mark(Qch.callees p).
Local Opaque Yi.
Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named(k f:funname):=bool_decide(f=k).
End QcHM.
Module QcHN.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QaNR Qcz QlR Qhg QT Qag Qao QcHL Qbp QeA QaX Qpj QDp QqT Qaf Qgq QJ Qab Qt7 QN QG Qak Qaz Qn1 Qul QDv.
Open Scope N_scope.
Local Abbreviation child_body:= (Yh guestFn_start_child).
Local Definition child_start_edges:= [declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.
Local Example child_start_route_checked:unique_route child_start_edges Yhok child_body Qhg.YYR/\ spine_check child_start_edges Yhok Y3i child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition Yhon:=before_mark Y3i Ynp.
Local Definition Yhoo(f:funname):=bool_decide(f=strlit "state_snapshot").
Local Definition Yhop:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].
Local Example child_prep_keeps_order_keys:List.forallb(fun k=>List.forallb(entry_ok k Yhoo)(functions guestAst) &&keeps_key k Yhoo Yhon)Yhop=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma Yhoq {F}(en caller:state 64 F):code en=Yi ->YcEE caller Ynp en ->forall key,List.In key Yhop ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(YfM _ _ _ _ _ Path)as(finish&Run&Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table&Kept).
rewrite<-(f_equal snd Same:globals finish=globals caller).
exact(Yap key Yhoo Table(Yhon,en)Code Kept _ _ Run).
Qed.
Local Lemma Yhor {F}(start caller:state 64 F):code start=Yi ->reached QG.entry_call start Qhg.YYR caller ->Ybpg(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route&Stops).
destruct(YeO _ _ _ _ _ _ Route Code At)as(en&Origin&Follow).
pose proof(YJ _ _ Code _ _ Origin)as Ce.
pose proof(Yts _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(YcEE caller(Dec(strlit "csnap")One(Const(n2w 0)) (Seq YgJ YcQr))en)in Path.
pose proof(YXB Y3i Yap4 caller en(strlit "csnap")One(Const(n2w 0)) (Seq YgJ YcQr)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(Yb4D Y3i Yap4 caller _ YgJ YcQr eq_refl Enter)as(checked&Prefix&Rest).
destruct(Yb4D Y3i Yap4 caller checked YcQp _ eq_refl Rest)as(guarded&Guard&Tail).
pose proof(YcEG caller guarded _ Tail)as Before.
destruct(Yb4D Y3i Yap4 caller guarded YcQq Ynp eq_refl Before)as(setup&Open&After).
assert(Cguard:code guarded=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(YbM _ _ guarded setup None Open Logic.I)as(vs&body&ls&rt&value&out&Args&Lookup&Run&_& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cguard Yadk Lookup)as ->.
pose proof(Ybph(set_locals ls(dec_clock guarded))out value Cguard Run)as(_&rec&Current&Order).
set(z:=set_locals(locals guarded)out)in*.
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(Yhoq z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp&sp&Fp&Sp&Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+rewrite K;[exact Sp|right;right;left;reflexivity].
+exact Le.
Qed.
Local Transparent Yi.
End QcHN.
Module QcHO.
Import Q2c Qaq Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbB3 Qjd QjS QG Qaf QJ SiteTracker Qag Qp6 QQ QT QN Qao.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QbB9 QBh QbBO Qafh QfW Qnw Qab Qaz QaD Qlg Qap QaA QaG Qjd QbBP Qav QoF Qc4 Qcg QbH Qfa Qfm QbBQ.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _(Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Lemma Yhos {F}(en t:state 64 F)rv:mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x/\ QJ.entry_call x(strlit "log_append")log_args body ls rt/\ evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root emitter en)Run)as(vs&b&ls&sh&w&z&last&Args&Look&_&Reader&At&Tail& ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@YtP F 2(strlit "u256_is_zero")eq_refl vs b ls sh Look(set_locals ls(dec_clock en))z _(proj1 M)Reader)as Read.
destruct(YMQ _ _ _ _ _ Tail)as[Zero|(u&Gate&Rest)].
- left;unfold test in Zero;cbn[Yh guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as<- <- ||discriminate Zero.
exact(f_equal(fun o=>fst o)Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(YfDN _ _ _ tail_checked _ en u last rv Ru Rest)as(x&fin&Rx&Split&Back).
destruct(YaE log_site _ _ _ _ eq_refl Split)as(done_&Call&End);apply YpX in End;subst fin.
destruct(YaD YF log_site x)as(cost&Work).
destruct(YCQ _ _ _ _ _ Call Work)as(lvs&lb&ll&lr&v&z' &_&A&L&B&_& -> &_).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.
Import Qae Qad Qcl.
Local Example heap_checks:forallb(YaG YfDR writer_family)(functions guestAst)=true/\ check_marks[]emitter=true/\Yg2 emitter=true/\excludes_site YmN YmT emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")Ynd emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yhot input ctxt s0 k en t parent cursor hp rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH parent ->YE en parent ->Yn en hp ->w2n hp<=w2n Yy ->Yhu en parent cursor ->scratchStart<=w2n cursor ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Y2l t parent(w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(Yhos en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- exact(Yf6l en t parent _ Same(YfBa en parent cursor Lower Fresh)).
- pose proof(YJ _ _(proj1 Me)_ _ At)as Cx.
destruct(YfDO input ctxt s0 k en x log_site log_args parent cursor D(proj1 M)Enter Fr Fresh Lower At(conj eq_refl eq_refl))as(l&data&Lo&Bounds&End&Field&Data&Count&Cap).
destruct(heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(YnV emitter en(w2n hp)(proj1 Me)NoReset YfDR Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
destruct(Yds x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Yds x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
destruct(YfBc(set_locals ls(dec_clock x))z parent l data 0 4 h entry v(path_mapped _ _ _ _ Me At)Fr Ptr(proj2 Bound)Field(conj Data(conj Count Cap))ltac:(lia)ltac:(lia)Bounds End Name Log Ex)as(_&Scratch).
apply(Yf6l z t parent _ Same);exact(Yf6k z parent(w2n data) (w2n cursor+1)ltac:(lia)Scratch).
Qed.
End QcHO.
Module QcHP.
Import Qag QcK Qam Qab Qak Qao.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBb Q7y QjA QcF QT QG QQ QJ Qaf Qac Qae Qar Qat QaC QbS.
Open Scope N_scope.
Import SourceSemantics.
Import Qai Qd2 Qan QaQ QY Qaq.
Import panProps.
Import Qah QjQ.
Import finite_map.
Import string.
Import mlstring.
Import QER QdZ Qbs.
Import panLang.
Import Qdu.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcGt Q7y QcGu QcHH QZ7 QcH0 Q2A QEJ QbMY Qdw QaE QZ QN.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbC Q5F Qbj QcHI QcHK QcHJ Q5v QbBP Qjd QjS QbFr QbFo QfH QaU QjV Qao QdD QaI Qaa Qae Qbn QdH QaG QbB3 Q70 Q0I QcH8 QcHL QcHN QcP Qjt Qpj Qi7.
Import Parameters.
Import QbB9 QcHO.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Abbreviation startup:=(Yh guestFn_frame_start).
Local Opaque Yi evaluate guestAst.
Local Example emitter_decl:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:YeV(strlit "move_ether")=true/\YeV(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QOj QKm Q2N.
Theorem Yhou input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)s child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) -> (exists dst,Yj s msg 32=Word dst/\Yca 20 owns dst) ->YE s child ->YH child ->Yj s child 112=Word msg -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbV bs tx log bo arr floor -> (forall en,reached startup s move en ->YbC en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhu s child(rec+n2w 103)%w) ->commit_rows s tx fence ->YNx s bs tx msg fence first ->YfZU bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun w=>watch w \/w2n child<=w2n w)s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered(dst&Target&QD)Active Fr Link Away Geo Journal(rec&Cur&Low&Gap&FreshS)RowsStart(from&extra&FromS&FromQuery&GroupS)p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:YE p child)by(change(YE(Yl p)child);now rewrite Frame).
assert(LinkP:Yj p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>Yj z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(Ycm p child 112 Mp Fr ltac:(lia)eq_refl)).
set(decl:=Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq Yvw Yk5):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p(Seq Yvw Yk5)(YD1 p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(YYD p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p Yvw(YD1 p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:YZ p bs tx msg fence first extra)by exact(YvA s p bs tx msg fence first extra Frame GroupS).
pose proof(Yrg p bs tx msg fence first owns extra(proj1 RegP)Extra)as Group.
assert(QF:Yca 20 wide from).
{ destruct FromQuery as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:Yj p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>Yj z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->Yek(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal(@globals _ _)Frame:globals p=globals s).
destruct(Yhol start s(proj1 M)Root)as(caller&Same&Path).
assert(Ordered:Ybpg(globals s)).
{ change(Ybpg(globals(Yl s)));rewrite Same;destruct Path as[R|Ch].
- exact(Ydxr start caller(proj1 M)R).
- exact(QcHN.Yhor start caller(proj1 M)Ch). }
destruct Ordered as(ptr&Name&fp&sp&Fp&Sp&RangeO);rewrite Cur in Name;injection Name as<-.
rewrite Yo in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,YN site(strlit "move_ether")args ->reached prologue p site x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->lower<=clock z ->YbB z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ (forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(YbI _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YJ _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(Yl p)tx fence);now rewrite Frame).
assert(Dst:Yj p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>Yj z msg 32)Frame)Target)).
destruct(Yhoh p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> &Sender&Recipient).
destruct(YcN x z _ _ _ _ _ r Cx(proj1 transfer_quiet)Enter Run Flow)as(value& ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o&ls0&rt0&V&E&Ex&Cl&N&Hp&Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h&old&fresh&warm&Ptr&Al&Max&_).
pose proof(YdaK p x site args(proj1 Mp)Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(Yhp p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp(conj Group(proj2 RegP)) (or_introl(Sub _ _(or_intror(conj eq_refl eq_refl))))Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold Ybz;right;right;right;right;right;auto).
pose proof(YP8 p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr&Cat);split;[exact(YdZ st bs tx msg fence first wide owns(fun b len O=>or_introl O)Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:YbB z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ (commit_rows z tx fence/\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)by(destruct B as(Rz& (_&Hi) &Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(Yhoj input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O(reached_trans _ _ _ _ _ _ Root Nested)Room Range(fun b len B=>or_introl(Sub b len B))_ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia)_ RowsEn Full Run Cut).
+intros a W;destruct(Covered a W)as(b&len&R&Fit);exists b,len;exact(conj(or_introl R)Fit).
+destruct QD as(Fit&Words);split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&Cell);exists b,len;exact(conj(or_introl R)Cell)].
+intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(YhoI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp(reached_trans _ _ _ _ _ _ At Read)(Order a Later)ltac:(unfold high in Later;lia)Body Time Room(fun b len B=>or_introl(Sub b len B))Addr Operand Ru). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(YbI _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(YJ _ _(proj1 Mp)_ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(Ygs x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold YfZL in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz&Above&W);split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|apply Above;rewrite Yo by(pose proof(w2n_lt child);lia);lia]].
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yo by(pose proof(w2n_lt child);lia);lia).
unfold YE in Ap,A;rewrite Ap in A;injection A as<-.
apply(YfBa z child(rec+n2w 103)%w Low).
apply(Yuq p z child(rec+n2w 103)%w Fr).
*change(Yhu(Yl p)child(rec+n2w 103)%w);now rewrite Frame.
*intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(YdaK p x site args(proj1 Mp)Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(YcN x z _ _ _ _ _ r Cx(proj2 transfer_quiet)Enter Run Flow)as(value& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:Yhu p child floorA)by(change(Yhu(Yl p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->YN q(strlit "emit_transfer_log")actual ->Yhu u child floorA).
{ intros q u actual Path H;apply(Yuq p u child floorA Fr Fresh);intros w Later.
refine(YYL input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(YfDQ input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr(AtEmitter site x args Caller Here)Low Re(Sub _ _(or_intror(conj eq_refl eq_refl)))Room(fun a W=>proj2(Range a W))Run)as(Rz&W).
split.
+split;[exact Rz|intros w[Old|High];[exact(W w Old)|]].
exact(YfR2 input ctxt s0 k p site x args _ ls rt child floorA w D(proj1 M)Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+intros owner actual A Name;rewrite(f_equal(@globals _ _)Frame:globals p=globals s),Cur in Name;injection Name as<-.
replace(w2n rec+104)with(w2n(rec+n2w 103)%w+1)by(rewrite Yo by(pose proof(w2n_lt child);lia);lia).
unfold YE in Ap,A;rewrite Ap in A;injection A as<-.
destruct(proj1 Re)as(h&os&fs&warm&Ptr&_&Max&_).
refine(Yhot input ctxt s0 k en z child floorA h value D M(reached_trans _ _ _ _ _ _ Rp At)Fr _ Ptr Max(AtEmitter site x args Caller Here)Low Run).
exact(eq_trans(proj2(Yaj _ _(proj1 Qkp.closed_active_frame)_ _ _ _(proj1 Mp) (proj1 Qkp.prologue_keeps_active)At))Ap).
Qed.
End QcHP.
Module QcHQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbi QaQ Qau Qar Qbs Qae Qbh Qdr Qaa QaL QbA Qad Qa7 QZ QaC Qde Qa0 Qbk QaT QaP.
Open Scope N_scope.
Theorem Yhov {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:offset<=168 ->offset<>152 ->offset<>160 ->YZ s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->YZ t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h&old&fresh&ws0&Ptr&A&Max&Bl&Tr&Fence&Msg&Top&Bs&Ts&Block&Tx&Warm&Gr&ND&Fits).
unfold Yn in Ptr;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YU b k msg 176 ->YA b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Avoid).
destruct(YcF s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YU;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaU t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaU s msg row item ->YaU t msg row item).
{ intros row item[<-|[<-|[]]] ((D&Word) &Len&Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yo by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:Ydc t top owns((old++fresh)++ws0)).
{ apply(Yls s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
Qed.
End QcHQ.
