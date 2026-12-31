From Candidate Require Import ProofBatch0085 ProofBatch0054 ProofBatch0096 ProofBatch0080 ProofBatch0098 ProofBatch0000 ProofBatch0034 ProofBatch0062 ProofBatch0045 ProofBatch0039 ProofBatch0007 ProofBatch0057 ProofBatch0123 ProofBatch0092 ProofBatch0013 ProofBatch0055 ProofBatch0075 ProofBatch0138 ProofBatch0006 ProofBatch0077 ProofBatch0024 ProofBatch0002 ProofBatch0139 ProofBatch0134 ProofBatch0089 ProofBatch0040 ProofBatch0047 ProofBatch0102 ProofBatch0011 ProofBatch0044 ProofBatch0140 ProofBatch0088 ProofBatch0023 ProofBatch0021 ProofBatch0069 ProofBatch0074 ProofBatch0012 ProofBatch0051 ProofBatch0003 ProofBatch0001 ProofBatch0063 ProofBatch0056 ProofBatch0049 ProofBatch0060 ProofBatch0059 ProofBatch0129 ProofBatch0130 ProofBatch0053 ProofBatch0070 ProofBatch0068 ProofBatch0067 ProofBatch0028 ProofBatch0114 ProofBatch0052 ProofBatch0029 ProofBatch0046 ProofBatch0032 ProofBatch0036 ProofBatch0119 ProofBatch0076 ProofBatch0061 ProofBatch0025 ProofBatch0026 ProofBatch0035 ProofBatch0020 ProofBatch0014 ProofBatch0082 ProofBatch0038 ProofBatch0005 ProofBatch0065 ProofBatch0050 ProofBatch0073 ProofBatch0041 ProofBatch0010 ProofBatch0081 ProofBatch0018 ProofBatch0128 ProofBatch0137 ProofBatch0093 ProofBatch0090 ProofBatch0125 ProofBatch0095 ProofBatch0118 ProofBatch0097 ProofBatch0104 ProofBatch0116 ProofBatch0132 ProofBatch0087 ProofBatch0004 ProofBatch0071 ProofBatch0037 ProofBatch0022 ProofBatch0136 ProofBatch0106 ProofBatch0124 ProofBatch0103 ProofBatch0019 ProofBatch0126 ProofBatch0066 ProofBatch0078 ProofBatch0127 ProofBatch0084 ProofBatch0120 ProofBatch0099 ProofBatch0121 ProofBatch0072 ProofBatch0083 ProofBatch0091 ProofBatch0117 ProofBatch0094 ProofBatch0131 ProofBatch0105 ProofBatch0112 ProofBatch0135 ProofBatch0079 ProofBatch0115 ProofBatch0133 ProofBatch0043 ProofBatch0113 ProofBatch0064 ProofBatch0111 ProofBatch0058 ProofBatch0042 ProofBatch0122 ProofBatch0100 ProofBatch0086 ProofBatch0109.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require FunctionalExtensionality PropExtensionality Relations ZArith List.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module Q6l.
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
Import QjI QaC QFG Qb3 Q0n QT QU Qan Qgo QbM QxJ Qai QJ QgT QcOZ QnN QY Qbi QaK QaQ QN QG Qbs Qy7 QrY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiE4 s bs tx key ->Ya s(strlit "addr")key ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->forall X,Y7 s bs tx msg fence first X ->frozen X(Ydk start)s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O(Ydk start)s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yem s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YpS s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Ygr s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k(Ydk start)input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yam t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first O/\frozen O(Ydk start)s t).
{ refine(YNW input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\ Y7 u bs tx msg fence first O/\frozen O(Ydk start)s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycs u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya4 u v bs tx msg fence first E O A)(frozen_frame O(Ydk start)s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Yt7 u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u(Ydk start)bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key(YoN s en tx 8 20 key Fr TxKey) (YoN s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Q6l.
Module Q4v.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import panSem panProps.
Import alist.
Import Base Classical.
Import words.
Import extra.
Import option.
Import alignment.
Import asm.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import HostMemory.
Import Classical.
Import panProps.
Import QaC Q0m Qb3 QYk Qas QZ QT QIq QHR QU QaE QQ QP5 Qac QbG QJ Qeh Qab Qcy QMK Q3t Q36 Qwn Qkf QkY Q1O QaK QVo QN Qat Qau QlS Qay QaT Qae Qa0 QcN Qaj Q4H Q4j QM8 QNX Qbw QaD QbM QxP Qaf Q4Q QNP Qfn Qbk Qbs Qak Qy7 Qad Q2h QTy Q0n Qan Qah Qai QgT QnN QY QaQ QG QKR QNO Q4R Q4z QRO Q4S SiteTracker Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy QU7.
Import QDG QXD QjI Qbi QxJ QEf Qaa.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation commit_body:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation credit_body:= (Yh guestFn_create_ether).
Local Abbreviation lookup_body:= (Yh guestFn_get_account).
Local Definition account_row:=Build_record_table 16 20 24 32.
  Definition kept_word(start:S)(log bs b p:word 64):= (w2n log+YP<=w2n b/\w2n(YD bs)+64<=w2n b) \/ (w2n p+8<=w2n bs/\QrY.Ydk start p).
Definition YjJk(start:S)(log:word 64)(s t:S)bs tx msg fence first:=forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X/\ forall b len p,X b len ->YC b len p ->kept_word start log bs b p ->memory t p=memory s p.
Lemma kept_trans start log(s x t:S)bs tx msg fence first:YjJk start log s x bs tx msg fence first ->YjJk start log x t bs tx msg fence first ->YjJk start log s t bs tx msg fence first.
Proof.
intros A B X R;destruct(A X R)as(Rx&Ka);destruct(B X Rx)as(Rt&Kb).
split;[exact Rt|intros b len p I W K;exact(eq_trans(Kb b len p I W K)(Ka b len p I W K))].
Qed.
Lemma kept_data start log(s t:S)bs tx msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YjJk start log s t bs tx msg fence first.
Proof.
intros D A B X R;split;[exact(YTa s t bs tx msg fence first X R D A B)|].
now rewrite(f_equal fst D:memory t=memory s).
Qed.
Lemma YjJl start log(s t:S)bs tx msg fence first:history_relocation_step log s t bs tx msg fence first ->Qcre.history_relocation_step log s t bs tx msg fence first ->YjJk start log s t bs tx msg fence first.
Proof.
intros A B X R;destruct(A X R)as(Rt&Hi);destruct(B X R)as(_&Lo).
split;[exact Rt|intros b len p I W[K|(K&_)]].
- exact(Hi b len I K p W).
- exact(Lo b len I Logic.I p(conj W K)).
Qed.
  Theorem YjJm(start en s t:S)bs pl rows n bo arr tx log builder msg fence first ret key:mapped en ->reached commit en jset s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YjAs s bs tx key ->Ya s(strlit "key")key ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ YjJk start log s t bs tx msg fence first.
Proof.
intros Map Visit Tables(Bg&Tg&Reads&Floor&Links&h0&r0&H0&Old&OldRow&Resident)K0 Before After Log Cap Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzq en s tx(proj1 Map)Visit Ts)as(tab&arg&value&_&Field&T&K&V).
unfold Ya in K0,K;rewrite K0 in K;injection K as<-.
destruct(YEG jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K0 V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
set(R:=fun st:S=>Yam st bs pl rows n bo arr tx log builder msg fence first).
assert(Layout:R z/\Yb2 z bs tx).
{ apply(Yfsw s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yz3 s bs pl rows n bo arr tx log builder msg fence first account_row tab Tables Member Field)as(h&row&H&_&Address&_&Ready&Apart).
unfold Yn in H,Ptr,H0;rewrite Ptr in H,H0;injection H as<-;injection H0 as<-;subst tab.
rewrite Field in Old;injection Old as Same.
assert(Chosen:r0=row)by exact(Ya9 s hp hp r0 row(proj1 OldRow)Ready(eq_sym Same)).
subst r0.
assert(Carry:Ybi z stop row).
{ refine(YebR s z hp stop log row Ready _(proj1 Span)Domain Byte Write).
intros x len b n0[-> ->]Seg;exact(Apart _ _ _ _ Own Seg). }
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaR z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yq current))in Current.
unfold Yn in Stop,H;rewrite Stop in H;injection H as<-.
rewrite Slot in Current;injection Current as Adr.
assert(Eq:current=row)by exact(Ya9 z stop stop current row(proj1 Linked)Carry(eq_sym Adr)).
subst current;exact Linked. }
pose proof(Yf0p hp stop row key Resident(proj1 Span))as Query.
assert(Q:Yf0t z(Yq row)key)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
assert(Step:forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X/\ forall b len p,X b len ->YC b len p ->kept_word start log bs b p ->memory t p=memory s p).
{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X Tables RX)as Group.
assert(GroupZ:Y7 z bs tx msg fence first O).
{ refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ O Group)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf0w z last bs tx msg fence first account_row(Yq row)key value rv O BsR TxR MsgR MapZ GroupZ Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(YvF last t bs tx msg fence first X End(Yd3 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post))|].
intros b len p I W Zone.
rewrite(f_equal(fun u:S=>memory u p)End:memory t p=memory last p),(Keep b len p(or_intror I)W).
pose proof RX as(h1&_&_&_&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H1;rewrite Ptr in H1;injection H1 as<-;destruct(Bounds b len I)as(_&_&Fit).
apply Write;[left;unfold YC in W;lia|].
unfold YC in W;destruct Zone as[(Hi&_)|(Lo&_)];lia. }
split;[exact(proj1(Step _ Tables))|exact Step].
Qed.
Lemma YjJn input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key(O:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start lookup_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(lookup_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Y7 s bs tx msg fence first O ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(n2w 88)(w2n bs+80-88) ->QrY.frozen O(QrY.Ydk start)s t.
Proof.
intros D start Visit U P Run Time Sponge TxKey BlockKey Ka RM Tables BsR TxR MsgR P88.
set(low:=QrY.Ydk start).
set(Q:=fun u:S=>Yam u bs pl rows n bo arr tx log builder msg fence first/\ Y7 u bs tx msg fence first O/\QrY.frozen O low s u).
enough(Pair:Q t)by exact(proj2(proj2 Pair)).
refine(YNW input ctxt initial k lookup_body s s t ret Q D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycs u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(YvF u v bs tx msg fence first O E A)(QrY.frozen_frame O low s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&X&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Yt7 u v _ _ _ _ _ _ hp next A Fr)|].
intros a W;rewrite(table_older_words _ _ _ _ Fr a(QrY.tracked_below u low bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)W));exact(Fz a W).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(QrY.resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key(YoN s en tx 8 20 key Fr TxKey) (YoN s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))).
Qed.
Theorem kept_lookup input ctxt s0 k lower bo s t rv addr bs pl rows n arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start lookup_body s ->evaluate(lookup_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "addr")addr ->YjJf s addr ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YjJk start log s t bs tx msg fence first.
Proof.
intros D start U P Root Run Time Addr(Read&_)Sponge Before J RM.
set(base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Group:YipW s bo)by(exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;auto).
destruct(YjAo s bo addr bs tx Group Read Bs Ts)as(Tk&Bk).
assert(Step:YjJk start log s t bs tx msg fence first).
{ intros X RX;set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(YjJb input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr O D Root U P Time Sponge Tables BsR TxR MsgR P88 RM Tk Bk Addr Run)as(Final&Hi).
pose proof(YjJn input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr O D Root U P Run Time Sponge Tk Bk Addr RM Tables BsR TxR MsgR P88)as Lo.
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Final)|].
intros b len p I W[(High&_)|(_&Low)].
- apply Hi;split;[unfold YC in W;lia|exists b,len;exact(conj(or_intror I)W)].
- apply Lo;split;[exact Low|exists b,len;exact(conj(or_intror I)W)]. }
exact(conj(proj1(Step base RM))Step).
Qed.
  Theorem YjJo(start entry t:S)bo saved key bs pl rows n arr tx log buf msg fence first ret:mapped entry ->Ya entry(strlit "addr")key ->Y8a bo saved entry -> (exists b x k,YjAx entry b x k) -> (forall p s w,reached commit entry p s ->Y8a bo w s ->Yipj s bo) ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yam entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(commit,entry)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YjJk start log entry t bs tx msg fence first.
Proof.
intros M Addr Joint Inputs Sites Journal Tables Run.
destruct(YjJZ entry bo saved M Inputs)as(b0&x0&k& (Bg&Tg&Named&Index) &Clear).
unfold Ya in Named,Addr;rewrite Addr in Named;injection Named as<-.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bg in Bs0;injection Bs0 as ->;rewrite Tg in Ts0;injection Ts0 as ->.
set(R:=fun z:S=>Yam z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
set(P:=fun z:S=>Y8a bo saved z/\YjAs z bs tx key/\ FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) /\R z/\YjJk start log entry z bs tx msg fence first).
assert(Same:forall s z,Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Data Dom Byte((Group&Slot) &Rows&J&Rs&Step).
refine(conj(conj(YipX s z bo Data Dom Byte Group)_) (conj(YjAt s z bs tx key Data Dom Byte Rows)(conj _(conj(Yzj s z bs pl rows n bo arr tx log _ msg fence first Data Dom Byte Rs) (kept_trans start log entry s z _ _ _ _ _ Step(kept_data start log s z _ _ _ _ _ Data Dom Byte)))))).
- unfold Yl;rewrite(f_equal fst Data:memory z=memory s);exact Slot.
- rewrite(f_equal snd Data:globals z=globals s);exact J. }
enough(Done:P t)by(destruct Done as(_&_&_&A&B);exact(conj A B)).
refine(Y13 entry t P ret M Run _(fun s z _=>Same s z)_(conj Joint(conj(conj Bg(conj Tg Index))(conj Journal(conj Tables(kept_data start log entry entry _ _ _ _ _ eq_refl eq_refl eq_refl)))))).
- intros s z E;exact(Same s z(f_equal(@Yx _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
- intros b u v value Kind Visit Eval(Current& (B&X&I) &J&Ru&Step).
pose proof(Sites b u saved Visit Current)as Pack.
pose proof Pack as(b1&p1&r1&n1&a1&x1&l1&f1&m1&e1&g1&T1&Before&After&_&J1&Cap&Order&KeyG&_).
pose proof T1 as(_&_&_&_&_&_&_&_&_&_&_&_&B1&X1&_).
rewrite B in B1;injection B1 as<-;rewrite X in X1;injection X1 as<-;rewrite J in J1;injection J1 as<-.
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct Kind as[->| ->].
+pose proof(YyM entry u key(proj1 M)Addr Visit)as K.
destruct(YjAu entry u v bo saved value key bs tx M Visit Pack B X K I Eval Current)as(Jv&Bv).
destruct(YjJm start entry u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value key M Visit Ru(conj B(conj X I))K Before After J Cap Eval)as(Rv&Next).
exact(conj Jv(conj Bv(conj(YipV u v jset _ log(proj1 Mu)eq_refl Eval J)(conj Rv(kept_trans start log entry u v _ _ _ _ _ Step Next))))).
+destruct(YjJQ u v bo saved value key bs tx Mu Pack B X I Eval Current(Clear u v value Visit Eval Current Pack B X I))as(Jv&Bv).
destruct I as(Reads&Floor&Links&_).
pose proof(YjJl start log u v bs tx msg fence first(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value Mu Ru Reads Floor Links Order KeyG Before After J Cap Eval)) (proj2(Qcri.history_covered_destroy_storage u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value Mu Ru Reads Floor Links Order KeyG Before After J Cap Eval)))as Next.
exact(conj Jv(conj Bv(conj(YipV u v clear_storage _ log(proj1 Mu)eq_refl Eval J)(conj(proj1(Next _ Ru)) (kept_trans start log entry u v _ _ _ _ _ Step Next))))).
Qed.
Theorem YjJp input ctxt s0 k lower bo word s t rv target bs pl rows n arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start credit_body s ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "addr")target ->YjJf s target ->Y8a bo word s -> (forall p u w,reached credit_body s p u ->Y8a bo w u ->Yipj u bo) ->w2n YG<=w2n bs/\w2n bs+80<=w2n log ->w2n bs<=w2n bo ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YjJk start log s t bs tx msg fence first.
Proof.
intros D0 start U P Root Run Cut Target Ready Joint Sites Order Below Journal0 Tables0.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D0)(YQ guestAst _ s0 D0)).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof(reached_root credit_body s)as Site.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
rewrite(proj1 Ms)in L.
destruct(Yeb _ _ _ _ _ _ _ _ Fn L)as(addr& -> &Addr&_).
assert(Key:Ya s(strlit "addr")addr).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some[ValWord addr])in A.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)(strlit "addr"))eqn:K;[injection A as ->;exact K|discriminate A]. }
unfold Ya in Target,Key;rewrite Key in Target;injection Target as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Look)as Tl.
set(q:=set_locals ls(dec_clock s))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Enter)as RootQ.
pose proof(Yipe bo word s q eq_refl Joint)as Jq.
pose proof(YjJg s q addr eq_refl Ready)as Rq.
pose proof(YvF s q bs tx msg fence first _ eq_refl Tables0)as Tq.
destruct(kept_lookup input ctxt s0 k lower bo q z ret addr bs pl rows n arr tx log buf msg fence first D0 U P RootQ Look ltac:(lia)Addr Rq(proj1 Order) (proj2 Order)Journal0 Tq)as(TablesZ&StepZ).
destruct(YjJh input ctxt s0 k lower bo word q z ret addr D0 U P RootQ Look ltac:(lia)Jq Addr Rq ltac:(intros b B;pose proof Tq as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_);change(globals q)with(globals s)in B;change(globals q)with(globals s)in Bs;rewrite Bs in B;injection B as<-;exact(conj(proj1 Order)Below)))as(JointZ&Fields).
pose proof(proj1 JointZ)as Group.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof TablesZ as(hp&old&fresh&warm&H&_&Hi&_).
assert(AddrB:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(YjJa _ s b fin hp rv addr AddrB Ms Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&Dom&Byte&AddrMid).
assert(Hp:Yn mid(Yab hp(n2w 56)))by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Ydi mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached credit_body s(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached credit_body s body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&Args&D&_).
assert(Fn2:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yak mid _ _ _ _ _ _ _ _(YJ _ _(proj1 Ms)_ _ At)Fn2 D)as ->.
assert(Bound:Ya(set_locals ps(dec_clock mid))(strlit "addr")addr).
{ unfold args in Args;cbn[extra.OPT_MMAP eval]in Args.
unfold Ya in AddrMid;rewrite AddrMid in Args.
destruct(FLOOKUP(locals mid)(strlit "a"))as[value|];[|discriminate Args];injection Args as<-.
unfold lookup_code in D;rewrite(YJ _ _(proj1 Ms)_ _ At),Fn2 in D.
destruct(_&&_)%bool in D;[injection D as Eps Er;subst ps sh;reflexivity|discriminate D]. }
assert(Copy:table_heap_frame z(set_locals ps(dec_clock mid))hp(Yab hp(n2w 56))).
{ constructor;[exact H|exact Hp| | | | |exact Dom|exact Byte|exact W].
- unfold Yab;apply aligned_align.
- lia.
- change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals b)(strlit "ts"));rewrite G,FLOOKUP_UPDATE;reflexivity. }
pose proof(YjB0 _ _ bo addr _ _ Group Fields Copy Bound)as Seed.
set(e:=set_locals ps(dec_clock mid))in*.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log));rewrite G,FLOOKUP_UPDATE.
exact(YipV q z lookup_body _ log(YJ _ _(proj1 M0)_ _ RootQ)eq_refl Look Journal0). }
assert(StepE:YjJk start log z e bs tx msg fence first).
{ destruct Copy as[Ha Next1 Al Span B1 T1 D1 E1 Words];intros X RX.
split;[exact(YGk z e bs tx msg fence first hp(Yab hp(n2w 56))X RX Ha Next1 Al Span B1 T1 D1 E1 Words)|].
intros b0 len p I W0 _;apply Words.
pose proof RX as(h1&_&_&_&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H1,Ha;rewrite Ha in H1;injection H1 as<-;destruct(Bounds b0 len I)as(_&_&Fit);unfold YC in W0;lia. }
pose proof(proj1(StepE _ TablesZ))as TablesE.
assert(Slot:Y8a bo word e).
{ split;[exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj Je TablesE)|].
rewrite<-(proj2 JointZ);unfold Yl;apply W.
pose proof(Yipf z bo hp Group H)as Fit.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YjJo start e last bo word addr bs pl rows n arr tx log buf msg fence first v(path_mapped _ _ _ _ Ms Child)Bound Slot Seed(fun p x w Visit Cr=>Sites p x w(reached_trans _ _ _ _ _ _ Child Visit)Cr)Je TablesE CallRun)as(_&StepL).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
assert(Returned:Yj t=Yj last)by exact(eq_trans(eq_trans End Finish)Frame).
assert(All:YjJk start log s t bs tx msg fence first).
{ refine(kept_trans start log s q t _ _ _ _ _(kept_data start log s q _ _ _ _ _ eq_refl eq_refl eq_refl)_).
refine(kept_trans start log q z t _ _ _ _ _ StepZ(kept_trans start log z e t _ _ _ _ _ StepE(kept_trans start log e last t _ _ _ _ _ StepL(kept_data start log last t _ _ _ _ _ _ _ _)))).
- exact(f_equal(@Yx _)Returned).
- exact(f_equal(@memaddrs 64 _)Returned).
- exact(f_equal(@be 64 _)Returned). }
exact(conj(proj1(All _ Tables0))All).
Qed.
End Q4v.
Module QcsF.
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
Import alignment.
Import Qau QeN Qat Qfw QaT Qa8 QN QT QJ QZ QaP Qel Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qit Qab QJ QN Qat Qad.
Import Qa8 Qln QBR Qx9 Qgl QdN QCh Qhl QjC QqE QsH Qel Qnq.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QzH Q3i.
Import panLang.
Open Scope N_scope.
  Definition joined_parts(parts V:word 64->N->Prop)(b:word 64)(n:N):=parts b n \/V b n.
Definition YjJq(zones:YzV)(V:word 64->N->Prop):YzV:=fun ad k b n=>YxO(zones ad k)b n/\forall p m,V p m ->YU b n p m.
Lemma YjJr {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)(V:word 64->N->Prop): (forall p n b len,YVl s hp tab size stride parts p n ->V b len ->YU p n b len) ->Yov s hp tab size stride parts(fun _ p=>records p) ->Yov s hp tab size stride(joined_parts parts V)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yl s tab 80=Word(n2w cap) ->Ywl parts tab stride ks ns ord cap ->Ywl(joined_parts parts V)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|Q];[exact(Apart q n Q)|].
assert(Sep:forall c k,Ytf tab ks ns ord cap stride c k ->YU q n c k).
{ intros c k S;destruct(Ceiling c k q n(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap(conj Layout(conj End(conj Min(conj Installed(conj Apart S))))))))))Q)as[L|R];[now right|now left]. }
unfold YoM;repeat split;apply Sep;unfold Ytf;auto 6. }
destruct Index as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto)))Apart).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Nx&Twice&Min&Ak&An&Ao&End).
split.
+exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _(proj1(proj1 Ready))End ltac:(lia)(proj2(proj2(proj1 Ready)80(n2w(2*half))ltac:(auto)))Apart).
+destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag W future Same;apply(Values i v R Tag W future);intros p n x Q Cell;apply(Same p n x(or_introl Q)Cell).
Qed.
Theorem YjJs {F}(s:state 64 F)hp dir parts records zones parts0 records0 zones0(V:word 64->N->Prop):YcW s hp dir parts records zones ->YcW s hp dir parts0 records0 zones0 -> (forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall b len,V b len ->YcL parts0 records0 zones0 b len) ->let more:=joined_parts parts V in let rs:=Yt6 s hp dir in let zs:=YjJq zones V in YcW s hp dir more rs zs/\ (forall b len,V b len ->YcL more rs zs b len) /\ forall c k,YcL parts records zones c k ->YcL more rs zs c k.
Proof.
intros D D0 Fit Prot more rs zs.
pose proof(YML _ _ _ _ _ _ D)as(H&Name&Base&Bounds&Index&Lists).
assert(Away:forall c k p len,YeK s hp dir parts rs zones c k ->V p len ->YU c k p len).
{ intros c k p len J In.
pose proof(YjIR s hp dir parts0 records0 zones0 c k p len D0(YH0 _ _ _ _ _ _ _ _ _ _ D0 J) (Prot p len In))as A.
unfold YU in*;lia. }
split.
- refine(conj H(conj Name(conj Base(conj _(conj _ _))))).
+intros c k[J|J];[exact(Bounds c k J)|exact(Fit c k J)].
+exact(YjJr s hp dir 20 24 parts rs V(fun c k p len J In=>Away c k p len(or_introl J)In)Index).
+destruct Lists as[At Rc Cov Sep Pair Lim];constructor.
*intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Hd&Buf).
pose proof(proj2(proj2(proj2(proj2(proj2 D0)))))as[At0 _ _ _ _ _].
destruct(At0 ad(A _ _ _ D0)k)as(l0&data0&n0&cap0&Slot0&W0&_&Cap0&_&_&_&Span0&Hd0&Buf0).
pose proof(eq_trans(eq_sym Slot)Slot0)as E;injection E as<-.
destruct W as(Wd&Wn&Wc),W0 as(Wd0&Wn0&Wc0).
pose proof(eq_trans(eq_sym Wd)Wd0)as E;injection E as<-.
pose proof(eq_trans(eq_sym Wc)Wc0)as E;injection E as E.
exists l,data,n,cap;do 8(split;[first[assumption|repeat split;assumption]|]).
assert(Lt:forall x,0<Yuu k ->x*Yuu k<=w2n Yy ->x<dimword 64).
{ intros x Pos X;pose proof(w2n_lt Yy);nia. }
assert(Ec:cap=cap0).
{ rewrite !N.mod_small in E by(apply Lt;[assumption|lia]);exact E. }
subst cap0.
assert(Clear:forall c m,YxO(zones0 ad k)c m ->forall p q,V p q ->YU c m p q).
{ intros c m(b&z&J&L&U)p q In.
pose proof(proj2(proj2(Prot p q In))ad k b z(A _ _ _ D0)J)as X;unfold YU in*;lia. }
split;[exists l,24;split;[split;[exact Hd|exact(Clear _ _ Hd0)]|lia]|].
exists data,(cap*Yuu k);split;[split;[exact Buf|exact(Clear _ _ Buf0)]|lia].
*intros ad A;destruct(Rc ad A)as(c&n&J&B);exists c,n;split;[now left|exact B].
*intros ad k c n A((b&m&J&L&U) &_).
destruct(Cov ad k b m A J)as(q&r&Old&Q&R);exists q,r;split;[now left|lia].
*intros ad peer k c n A B((b&m&J&L&U) &_).
specialize(Sep ad peer k b m A B J);unfold YU in*;lia.
*intros ad peer k j A B Diff c n q r((b&m&J&L&U) &_) ((v&t&W&X&Y) &_).
specialize(Pair ad peer k j A B Diff b m v t J W);unfold YU in*;lia.
*intros ad k c n A((b&m&J&L&U) &_);specialize(Lim ad k b m A J);lia.
- split.
+intros p len In;split;[exists p,len;split;[right;exact In|lia]|split].
*intros ad A;pose proof(Away ad 40 p len(or_intror(or_introl(conj A eq_refl)))In);unfold YU in*;lia.
*intros ad k c n A(_&Clear);specialize(Clear p len In);unfold YU in*;lia.
+intros c n((b&m&J&L&U) &Ad&Zone);split;[exists b,m;split;[now left|lia]|split].
*intros ad A;exact(Ad ad(A _ _ _ D)).
*intros ad k q r A((v&t&W&X&Y) &_).
specialize(Zone ad k v t(A _ _ _ D)W);unfold YU in*;lia.
Qed.
End QcsF.
Module QUk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 QkK Qel QoN Qq7 QJ Qae Qaa Qab Qan QQ QN QT Qad Qby Qay Qln.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz.
Import Qa8 Qau QaT QeN Qb2 Q2B QcA Qcy QBs Q3i Qhj.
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
Import QeL QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qan Qaa QbY Qc7 Qgn QaM Qab QXc.
Import QaZ QaP.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qat Qau QeJ Qct QBs QDo Q3h QpL.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QzH Qwr QzI QoA Qhj.
  Import Q5b QEm QVJ Qdu QcsF Q44 QuD Q8o QBT QaK QaQ QsH Qel QST QdB Qau Qas Qt8 QcD.
Import panLang.
Open Scope N_scope.
  Definition YjJt(s:S)hp bo arr(V:word 64->N->Prop)(b:word 64)(len:N):=V b len \/(b=bo/\len=Ydl bo arr) \/ (exists dir parts zones,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) /\ YeK s hp dir parts(Yt6 s hp dir)zones b len) \/ (exists r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) /\ YaD s hp r/\YV r b len) \/ (exists w item,Yb0 s hp w item/\YV item b len/\w2n arr+128<=w2n b).
Theorem YjJu(start s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor ceiling msg fence first(X:word 64->N->Prop):let V:=Yh6 raw rdata rcap stable sdata scap in mapped s ->w2n bs+80<=w2n bo ->QrY.Ydk start pl -> (forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->QrY.Ydk start w) ->YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall b len p,YjJt s hp bo arr V b len ->YC b len p ->memory t p=memory s p) -> (forall p,QrY.Ydk start p ->w2n p+8<=w2n bs ->memory t p=memory s p) -> (forall b len,YjJt s hp bo arr V b len ->X b len) ->Y7 t bs tx msg fence first X ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YFK t bs pl rows n bo arr tx log buf c dir floor ceiling ->system_builder_geometry s bs tx arr buf floor ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs t/\ forall b len,YjJt t top bo arr V b len ->YjJt s hp bo arr V b len.
Proof.
intros V M Order PlLow WorldLow(Live&h&Lim&At&_&Slot)H Top Span D B Keys Ws High Low Own Tx Group Scan Geo Jn Sk.
pose proof At as(Ptr&_);unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(fun b len=>YjJ4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(_&Cat&SlotR&SlotS&FitR&FitS&Heads&Tail& (VLow&Rows&Index&W) &Cache).
destruct W as(d0&parts0&records0&zones0&buf0&floor0&W&Protect).
pose proof W as(Dir0&_&Addr0&Range0&_).
pose proof Cat as((Bs&Pl88&PlBs&RowsLow&RowsEnd&Pay48&Pay56) & (idx&Out) &Idx&_).
pose proof Out as(ho&key&log0&hdr&tab0&Ho&Ks&Js&Jc&_&_&BoLow&BoArr&Fields&_).
assert(Small:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(BoWord:forall off,off<=80 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w).
{ intros off O;apply(High bo(Ydl bo arr));[right;left;auto|].
unfold YC,Ydl;rewrite Yo by lia;lia. }
assert(PlWord:forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w).
{ intros off O;assert(E:w2n(pl+n2w off)%w=w2n pl+off)by(apply Yo;pose proof(w2n_lt bs);destruct O as[-> | ->];lia).
apply Low;[apply(QcqC.low_spot_up start pl);[exact PlLow|lia]|destruct O as[-> | ->];lia]. }
assert(HeadWord:forall l,V l 24 ->forall a,header_word l a ->memory t a=memory s a).
{ intros l In a(off&O& ->);apply(High l 24);[left;exact In|].
pose proof(Fit l 24 In);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);destruct O as[->|[->| ->]];lia).
destruct O as[->|[->| ->]];lia. }
assert(Vr:V raw 24)by(left;auto).
assert(Vs:V stable 24)by(right;right;left;auto).
  pose proof Live as(h1&world&item&P1&Work&Wc&Place&Gap).
unfold Yn in P1;rewrite H in P1;injection P1 as<-.
pose proof Wc as(WsName& (WsDom&WsSlot) &ItemWidth&ItemRoom&ItemReady).
pose proof(WorldLow world WsName)as WLow.
pose proof(YlI s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work))Wc)as CFit.
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&Eq&TabEnd&BoundLe&Graph).
unfold Yl in WsSlot;rewrite Eq in WsSlot;injection WsSlot as ETab;rewrite<-ETab in ItemRoom;pose proof(f_equal(@w2n 64)ETab)as NTab.
assert(CacheWord:forall p k,Yoo world item p k ->forall a,YC p k a ->memory t a=memory s a).
{ intros p k Reg a In;destruct Reg as[(-> & ->)|Sg].
- apply Low;[apply(QcqC.low_spot_up start world);[exact WLow|unfold YC in In;lia]|unfold YC in In;lia].
- pose proof(Yt3 s hp item ItemReady p k Sg)as Head;unfold YC in In.
destruct(Gap p k Sg)as[E|(E&_)].
+apply Low;[apply(QcqC.low_spot_up start world);[exact WLow|lia]|lia].
+apply(High p k);[do 4 right;exists world,item;exact(conj Wc(conj Sg E))|exact In]. }
assert(NewCache:Yb0 t top world item)by exact(YiZ s t hp top world item Wc(proj1 Span)Ws D B(fun p k a R I=>CacheWord p k R a I)).
  pose proof Tx as(ht&old&fresh&warm&Ht&Al&Lt&_&_&_&_&_&Bt&Tt&Ro&Rf&Rw&RGroup&_&XFit).
unfold Yn in Ht;rewrite Top in Ht;injection Ht as<-.
assert(RowApart:YuN t bs(fun items=>forall r,List.In r items ->Yav X r)).
{ intros h items Bind Ready r In.
assert(E:items=old).
{ refine(Ywq t h top bs _ items old Bind Ro _ _).
- intros q Q;exact(YaQ t h q(Ready q Q)).
- intros q Q;exact(proj1(proj1 RGroup q ltac:(apply in_or_app;left;apply in_or_app;now left))). }
subst items;exact(proj2(proj1 RGroup r ltac:(apply in_or_app;left;apply in_or_app;now left))). }
assert(NewLive:YdS start t bs arr).
{ exists top,world,item;split;[exact Top|split;[exact Work|split;[exact NewCache|split]]].
- exists lo,hi;split;[exact Min|].
refine(YrK s t world bs lo hi tab Forest Eq _ _).
+exact ItemRoom.
+intros a A1 A2;apply Low;[apply(QcqC.low_spot_up start world);[exact WLow|lia]|lia].
- intros b len Sg;destruct(Gap b len Sg)as[E|(E&_)];[now left|right;split;[exact E|]].
intros h items Bind Ready r In c0 k0 Sc.
refine(RowApart h items Bind Ready r In b len c0 k0 _ Sc).
apply Own;do 4 right;exists world,item;exact(conj Wc(conj Sg E)). }
  assert(Kin:forall k,List.In k[strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";Yag false;sk_key;strlit "journal_cap";strlit "bs";strlit "bo"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;apply Keys;unfold Yhh;cbn[List.In]in I|-*;tauto. }
destruct Geo as[GBuf GOrder GKeyEnd GBase GAlign GHigh GFloor].
pose proof(YML _ _ _ _ _ _ Dir0)as Mini.
assert(NewDir:YcW t top d0 parts0(Yt6 s hp d0)zones0).
{ refine(Yp7 s t hp top d0 parts0 parts0 _ zones0 Mini M D B Top(proj1 Span)(or_introl eq_refl)_ _).
- apply Kin;cbn;tauto.
- intros b len Pc a In;refine(High b len a _ In);right;right;left;exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|exact Pc]. }
assert(Protect0:forall b len,V b len ->YcL parts0(Yt6 s hp d0)zones0 b len).
{ intros b len In;destruct(Protect b len In)as(C1&C2&C3);split;[exact C1|split].
- intros ad A;exact(C2 ad(A _ _ _ Dir0)).
- intros ad k p l A;exact(C3 ad k p l(A _ _ _ Dir0)). }
assert(IndexSame:forall r,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq r)) ->YaD t top r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) /\YaD s hp r).
{ intros r Nm Ready.
destruct Idx as(h1&log1&buf1&items&r0&Old1&_&_&_&_&_&_&_&_&_&Nm0&_&_&Ready0&_).
unfold Yn in Old1;rewrite H in Old1;injection Old1 as<-.
assert(ReadyT:YaD t top r0).
{ pose proof Ready0 as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(Yf8 s t hp top _ _ _(table_lanes r0)_ Content(proj1 Span)Wd eq_refl D B _).
intros b len a Seg Word;refine(High b len a _ Word);do 3 right;left;exists r0;split;[exact Nm0|split;[exact Ready0|exact Seg]]. }
assert(E:r=r0).
{ apply(Ya9 t top top r r0(YaQ t top r Ready)(YaQ t top r0 ReadyT)).
rewrite(Kin(Yag false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(conj Nm0 Ready0). }
assert(CacheSame:forall w it,Yb0 t top w it ->w=world/\it=item).
{ intros w it(L1& (_&L2) &_&_&L3);destruct NewCache as(N1& (_&N2) &_&_&N3).
rewrite N1 in L1;injection L1 as<-;unfold Yl in L2,N2;rewrite N2 in L2;injection L2 as E;split;[reflexivity|].
exact(Ya9 t top top it item(YaQ t top it L3)(YaQ t top item N3)(eq_sym E)). }
split.
2:{ intros b len[R|[R|[R|[R|R]]]].
- now left.
- right;now left.
- right;right;left;destruct R as(dn&ps&zs&Nm&Pc).
assert(dn=d0)by(rewrite(proj1(proj2 NewDir))in Nm;now injection Nm);subst dn.
exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|].
refine(YwP s t hp top d0 parts0 parts0 _ zones0 Mini _ b len(YH0 _ _ _ _ _ _ _ _ _ _ NewDir Pc)).
intros p k J a In;refine(High p k a _ In);right;right;left;exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|exact J].
- do 3 right;left;destruct R as(r&Nm&Ready&Sg);destruct(IndexSame r Nm Ready)as(Q1&Q2);exists r;auto.
- do 4 right;destruct R as(w&it&Wt&Sg&Hb);destruct(CacheSame w it Wt)as(-> & ->).
exists world,item;exact(conj Wc(conj Sg Hb)). }
split;[exact NewLive|exists top;split;[exact(proj2 Span)|]].
  assert(NewCat:YbT t bo arr pl rows n bs c).
{ refine(YeFq s t bs pl rows n bo arr tx log buf c dir floor idx idx ceiling msg fence first ltac:(constructor;assumption)Out _ Bs Jn _ _ _ Group Scan).
- exact Sk.
- intros k I;apply Kin;cbn[List.In]in I|-*;tauto.
- destruct Fields as(F1&F2&F3&F4);split;[rewrite Kin by(cbn;tauto);exact F1|split;[exact F2|split]].
+destruct F3 as(hf&Hf&Fl);unfold Yn in H;rewrite H in Hf;injection Hf as<-.
exists top;split;[exact Top|lia].
+intros off v In;destruct(F4 off v In)as(O&Dm&Cell);split;[exact O|split;[rewrite D;exact Dm|]].
unfold Yl in*;rewrite BoWord by lia;exact Cell.
- split;[rewrite Kin by(cbn;tauto);exact Bs|do 4(split;[assumption|])].
unfold Yl in*;rewrite !PlWord by tauto;exact(conj Pay48 Pay56). }
split;[split;[exact Top|split;[exact NewCat|]]|split].
2:{ intros h items Bind Ready q Q b bytes Sg.
refine(RowApart h items Bind Ready q Q bo _ b bytes _ Sg);apply Own;right;left;auto. }
2:{ unfold Yl in*;rewrite BoWord by lia;exact Slot. }
split;[split;[rewrite D;exact(proj1 SlotR)|unfold Yl;rewrite BoWord by lia;exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold Yl;rewrite BoWord by lia;exact(proj2 SlotS)]|].
split;[apply(YjJ3 s t _ _ _ _ hp top);[exact(HeadWord raw Vr)|exact Span|exact FitR]|].
split;[apply(YjJ3 s t _ _ _ _ hp top);[exact(HeadWord stable Vs)|exact Span|exact FitS]|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact VLow|split;[|split]].
+intros h items Bind Ready r In b n0 c0 k0 Vb;exact(RowApart h items Bind Ready r In b n0 c0 k0(Own b n0(or_introl Vb))).
+intros r Nm Ready;destruct(IndexSame r Nm Ready)as(Q1&Q2);exact(Index r Q1 Q2).
+pose proof NewCat as(_&_&_&hw&dw&pw&rw&zw&bufw&fw&DirW&Views&AddrW&RangeW&BufW&KeyEndW&Pr1&Pr2&Pr3&Pr4).
pose proof(proj1 DirW)as Hw;unfold Yn in Hw;rewrite Top in Hw;injection Hw as<-.
assert(dw=d0)by(pose proof(proj1(proj2 DirW))as E1;pose proof(proj1(proj2 NewDir))as E2;rewrite E1 in E2;now injection E2);subst dw.
destruct(YjJs t top d0 pw rw zw parts0(Yt6 s hp d0)zones0 V DirW NewDir)as(J&JV&JP).
{ intros b len In;pose proof(proj1(proj2(proj2(proj2 Dir0))));pose proof(VLow b len In);pose proof(Fit b len In).
destruct(XFit b len(Own b len(or_introl In)))as(X1&X2&X3);lia. }
{ exact Protect0. }
exists d0,(joined_parts pw V),(Yt6 t top d0),(YjJq zw V),bufw,fw;split;[|exact JV].
split;[exact J|split;[split|split]].
*intros its Bind Ready r In b len Sg;exact(JP b len(proj1 Views its Bind Ready r In b len Sg)).
*intros r Nm Ready b len Sg;exact(JP b len(proj2 Views r Nm Ready b len Sg)).
*destruct AddrW as(Q1&Q2&Q3);split;[exact Q1|split].
-- intros ad A;exact(Q2 ad(A _ _ _ DirW)).
-- intros ad k b len A((q&r&J0&L&U) &_);specialize(Q3 ad k q r(A _ _ _ DirW)J0);lia.
*exact(conj RangeW(conj BufW(conj KeyEndW(conj(JP _ _ Pr1)(conj(JP _ _ Pr2)(conj(JP _ _ Pr3)(JP _ _ Pr4))))))).
- intros w0 it Lv b len Sg Hb p k In.
destruct(CacheSame w0 it Lv)as(-> & ->).
exact(Cache world item Wc b len Sg Hb p k In).
Qed.
End QUk.
Module Q5g.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import panSem panProps.
Import alist.
Import Base Classical.
Import words.
Import extra.
Import option.
Import alignment.
Import asm.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import HostMemory.
Import Classical.
Import panProps.
Import QaC Q0m Qas QT QIq QHR QU QQ Qac QJ Qab QMK Q3t Qkf QN Qau QlS Qay QaT Qae Q4H Q4j QM8 QNX Qbw QaD QbM Qaf Q4Q Qfn Qbk Qbs Qak Qad Q2h QTy Qan Qah Qai QnN QY QG Q4R Q4z QRO Q4S SiteTracker Q4I Q4T ReceiptHistoryRelocationStep Q3f ReceiptHistoryCoveredDestroy.
Import panLang.
Import Qa7 Qag.
Open Scope N_scope.
Import QU QaC Qas QT QbU Qan Qah QQ Qac Qai QJ Q3Q QYN QZI Qjx QcB Qj5 QY QN QG Qay Qd3 Qco QgL Qd6 QfJ QIq QHR QFe Q2Z Qkq Q0K QNX Qae Qbs QE7 QUl Qab QaT Q4u Q4n Q4v Qdv Qya.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation commit_body:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation credit_body:= (Yh guestFn_create_ether).
Local Abbreviation lookup_body:= (Yh guestFn_get_account).
Local Definition account_row:=Build_record_table 16 20 24 32.
  Theorem YjJv input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgO start lookup_body en ->reached QG.entry_call start lookup_body en ->evaluate(lookup_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->YbE mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Query Reg Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(B:owns bs 80)by(apply Included;left;left;left;left;auto).
assert(X:owns tx 72)by(apply Included;left;left;right;auto).
exact(YiMK _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included(ex_intro _ key(conj Arg Query)) (YiML _(or_intror(or_introl eq_refl))en lower bs tx msg fence first owns key(path_mapped _ _ _ _ M Root)B X Arg Query)Reg Links).
Qed.
Theorem YjJw input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)s t rv target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun u=>YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw u in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YgO start credit_body s ->reached QG.entry_call start credit_body s ->evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya s(strlit "addr")target ->Yca 20 owns target ->YbF s log ->YbX bs tx log bo arr floor ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->w2n(YD bs)+64<=w2n arr+128 ->reg s ->reg t.
Proof.
intros D0 start reg U P Nib Sponge PlBs(out&Out&Under)Root Run Cut Room Included Target Query(Jn&Cap)Geo KeyG KeyEnd(Reg&Links).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D0)(YQ guestAst _ s0 D0)).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof(reached_root credit_body s)as Site.
assert(Low:w2n pl<=floor/\w2n pl<=w2n arr+128)by(destruct Geo as(G1&G2&G3&G4&G5);lia).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&L&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
rewrite(proj1 Ms)in L.
destruct(Yeb _ _ _ _ _ _ _ _ Fn L)as(addr& -> &Addr&_).
assert(Key:Ya s(strlit "addr")addr).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some[ValWord addr])in A.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)(strlit "addr"))eqn:K;[injection A as ->;exact K|discriminate A]. }
unfold Ya in Target,Key;rewrite Key in Target;injection Target as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Look)as Tl.
set(q:=set_locals ls(dec_clock s))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Enter)as RootQ.
destruct(YjJv input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns q z ret addr D0 U P Nib Sponge PlBs(proj1 Low)(proj2 Low) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Under Enter)))RootQ Look ltac:(lia)Room Included Addr Query(Ygz s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg) (Ycc s q eq_refl Links))as(RegZ&LinksZ).
pose proof(proj1 RegZ)as TablesZ.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof TablesZ as(hp&old&fresh&warm&H&_&Hi&_).
assert(AddrB:Ya b(strlit "addr")addr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(YjJa _ s b fin hp rv addr AddrB Ms Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&Dom&Byte&AddrMid).
assert(Hp:Yn mid(Yab hp(n2w 56)))by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Ydi mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached credit_body s(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached credit_body s body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&Args&D&_).
assert(Fn2:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yak mid _ _ _ _ _ _ _ _(YJ _ _(proj1 Ms)_ _ At)Fn2 D)as ->.
assert(Bound:Ya(set_locals ps(dec_clock mid))(strlit "addr")addr).
{ unfold args in Args;cbn[extra.OPT_MMAP eval]in Args.
unfold Ya in AddrMid;rewrite AddrMid in Args.
destruct(FLOOKUP(locals mid)(strlit "a"))as[value|];[|discriminate Args];injection Args as<-.
unfold lookup_code in D;rewrite(YJ _ _(proj1 Ms)_ _ At),Fn2 in D.
destruct(_&&_)%bool in D;[injection D as Eps Er;subst ps sh;reflexivity|discriminate D]. }
assert(Copy:table_heap_frame z(set_locals ps(dec_clock mid))hp(Yab hp(n2w 56))).
{ constructor;[exact H|exact Hp| | | | |exact Dom|exact Byte|exact W].
- unfold Yab;apply aligned_align.
- lia.
- change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals b)(strlit "ts"));rewrite G,FLOOKUP_UPDATE;reflexivity. }
set(e:=set_locals ps(dec_clock mid))in*.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Included;right;auto).
pose proof(path_mapped _ _ _ _ Ms Child)as Me.
assert(Mz:mapped z).
{ pose proof(path_mapped _ _ _ _ Ms Enter)as Mq;destruct(evaluate_invariants _ _ _ _ Look)as(Dz&_&_&_&_&_&Cz&_).
split;[rewrite Cz;exact(proj1 Mq)|rewrite Dz;exact(proj2 Mq)]. }
assert(Name:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals e)k0=FLOOKUP(globals z)k0).
{ intros k0 Ne;change(FLOOKUP(globals mid)k0=FLOOKUP(globals b)k0);rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[congruence|reflexivity]. }
assert(RegE:YbE e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(Yhr z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp(Yab hp(n2w 56))Mz RegZ Owned Room Copy _ _);apply Name;discriminate. }
pose proof(YuA z e bs tx msg fence first owns hp(Yab hp(n2w 56))TablesZ Copy LinksZ)as LinksE.
assert(Keep:forall k0,(k0=strlit "journal" \/k0=strlit "journal_cap" \/k0=strlit "sk_buf") ->FLOOKUP(globals e)k0=FLOOKUP(globals s)k0).
{ intros k0 K0;rewrite Name by(destruct K0 as[->|[->| ->]];discriminate).
assert(C:forallb(fun g=>forallb(Qag.entry_ok g Ydx)(functions guestAst) &&keeps_key g Ydx lookup_body) [strlit "journal";strlit "journal_cap";strlit "sk_buf"]=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in C;specialize(C k0 ltac:(cbn;destruct K0 as[->|[->| ->]];tauto)).
apply Bool.andb_true_iff in C as(C1&C2).
exact(Yap k0 _ C1(lookup_body,q)(YJ _ _(proj1 M0)_ _ RootQ)C2 _ z Look). }
assert(NamesE:YbF e log)by(split;rewrite Keep by tauto;assumption).
pose proof(Ya8 _ _ _ _ _ _ _ _ Child Run CallRun)as Tc.
assert(Last:YbE last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw last).
{ refine(YikQ e last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns addr v Me Bound Query Included Room NamesE Geo _ RegE CallRun ltac:(lia)LinksE).
intros u0 v0 value At0 R0 L0 Eval0 T0.
pose proof(YnC e u0 commit clear_storage(or_introl eq_refl)(proj1 Me)At0)as Bind.
refine(YigL u0 v0 lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value(path_mapped _ _ _ _ Me At0)Included Room _ Geo _ KeyEnd R0 Eval0 T0 L0).
- split;rewrite Bind;first[exact(proj1 NamesE)|exact(proj2 NamesE)|cbn[transfer_table_bindings List.map List.In];tauto].
- rewrite Bind by(cbn[transfer_table_bindings List.map List.In];tauto);rewrite Keep by tauto;exact KeyG. }
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
assert(Returned:Yj t=Yj last)by exact(eq_trans(eq_trans End Finish)Frame).
exact(conj(Ygz last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Returned(proj1 Last)) (Ycc last t Returned(proj2 Last))).
Qed.
End Q5g.
Module QIg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qeu QoN Qq7 QJ Qae Qai Qab Qan QQ QG QN QT Qac Qag Qby Qay Qln QbI Qch Qfj Qfe QsH QuD Qcv.
Open Scope N_scope.
Import Qat Qcc.
Import Qiz.
Import Qa8 Qau QaT Q2B Qeu QBs Q3i.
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
Import Qah QeL QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import Qcb Qan Qag QbY Qak Qac Qc7 Qgn QaM Qab QXc.
Import Qav QaP.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qat Qau QBs QDo Q3h.
Import QaC Qas QHR QaE Q3t Q36 Qwn Qkf QaK QbM Qbs Q2h QTy QnN Q4R Q4z QRO Q4S Q4I ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa9 Qdv QbU Q3Q Q2T QcB Qj5 Qco Qcw Qd6 Q2q Q4v QUk Q5g QzH Qwr QzI Q1C.
Import alignment.
Import panLang.
Import QRH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation credit_body:= (Yh guestFn_create_ether).
Local Abbreviation Ydk:=QrY.Ydk.
Example credit_heap_checks:check_marks[]credit_body=true/\Yg5 credit_body=true/\ excludes_site YmH YmR credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example credit_key_checks:forallb(fun g=>forallb(Qag.entry_ok g YdUE)(functions guestAst) &&keeps_key g YdUE credit_body) (strlit "ws"::strlit "ts"::Yhh)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjJx(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:let V:=Yh6 raw rdata rcap stable sdata scap in YjIy s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->forall b len,YjJt s hp bo arr V b len ->w2n bo<=w2n b.
Proof.
intros V(H&Cat&_&_&_&_&_&_& (Low&_&_&dir&parts&records&zones&buf&floor& (Dir&_&Addr&Range&_) &_) &_)b len R.
pose proof Cat as(_& (idx&h0&key&log0&hdr&tab0&_&_&_&_&_&_&_&BoEnd&_) & (h&log&buf0&items&r&Ptr&_&_&_&_&_&_&_&_&_&Name&_&RLow&RReady&_) &_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct R as[R|[(-> &_)|[(d&ps&zs&Nm&Pc)|[(q&Nm&Ready&Sg)|(w&it&_&_&High)]]]].
- specialize(Low b len R);lia.
- lia.
- assert(d=dir)by(rewrite(proj1(proj2 Dir))in Nm;now injection Nm);subst d.
pose proof(Yvv s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Addr b len(YH0 _ _ _ _ _ _ _ _ _ _ Dir Pc));lia.
- pose proof(Yt3 s hp q Ready b len Sg)as Head.
rewrite Name in Nm;injection Nm as E;rewrite<-E in Head;lia.
- lia.
Qed.
Section Settled.
Context(start:S)(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64) (tx log buf dir:word 64)(floor:N)(msg fence first packet stop:word 64)(owns:word 64->N->Prop) (held:word 64->word_lab 64->Prop).
Let V:=Yh6 raw rdata rcap stable sdata scap.
Let ready:=YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs.
Let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
  Definition settled(u:S):=ready u/\ YbE u bs pl rows n bo arr tx log buf c dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yaw u/\ (exists hp,Yn u hp/\forall b len,YjJt u hp bo arr V b len ->owns b len) /\ YbF u log/\FLOOKUP(globals u)(strlit "bal_key_buf")=Some(ValWord buf) /\ FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) /\ forall p v,held p v ->memory u p=v.
  Definition YjJy:= (forall b len,base b len ->owns b len) /\w2n msg+176<=w2n packet/\ YbX bs tx log bo arr floor/\w2n(YD bs)+64<=w2n bo/\ Yal bs tx/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ydk start pl/\w2n pl<=w2n bs/\ forall p v,held p v ->exists b len,owns b len/\YC b len p/\w2n log+YP<=w2n b/\w2n(YD bs)+64<=w2n b.
  Definition credited(target:word 64):=88<=w2n target/\w2n target+27<=w2n bs+80 \/aligned 3 target/\owns target 24.
End Settled.
Theorem YjJz input ctxt s0 k lower out en u v rv target bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yaf en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yaf en credit_body u ->YjJy start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held -> (forall w,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w) ->Ydk start w) ->Ya u(strlit "addr")target ->credited bs owns target ->evaluate(credit_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held u ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held v.
Proof.
intros D start U P Out UnderEn Limit BoName Visit(Base&Room&Geo&KeyBo&KeyTx&BufLo&BufAl&BufHi&PlLow&PlBs&HeldAt)World Addr Target Run Cut(Ready&Reg&Links& (hp&H&Region) &Names&BufG&Sk&Held).
assert(M0:mapped start)by(exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ UnderEn Visit))as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Mu.
pose proof Geo as(G1&G2&G3&G4&G5).
pose proof PlLow as(PlSp&PlNib&_).
pose proof Reg as(Tables&Packet).
assert(Msg:Yam u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(Yd3 u bs tx msg fence first owns _(fun b len I=>Base b len(or_introl I))Tables).
assert(P88:owns(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;split;reflexivity).
pose proof Tables as(h1&o1&f1&w1&Ptr1&_&Lim1&_&_&_&_&_&Bs1&Ts1&_&_&_&_&_&Bounds).
unfold Yn in H,Ptr1;rewrite H in Ptr1;injection Ptr1 as<-.
assert(Query:Yca 20 owns target).
{ destruct Target as[(T1&T2)|(Al&Own)];[|exact(Yifr u bs tx msg fence first target owns Tables Own Al)].
pose proof(w2n_lt(YD bs))as KLt;pose proof(w2n_lt tx)as TLt.
split;[lia|].
intros a(j&J& ->);exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YC;change(w2n(n2w 88:word 64))with 88;rewrite(YoB target 20 j ltac:(lia)J);lia. }
assert(Group:YipW u bo)by(exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj(proj1 Names)Msg)).
assert(Site:YjJf u target).
{ refine(YjJj u bo target Group(Yj0W u bo Group Links)_).
intros b0 t0 B0 T0;rewrite Bs1 in B0;injection B0 as<-;rewrite Ts1 in T0;injection T0 as<-.
destruct Target as[(_&T2)|(Al&Own)];[left;exact T2|right;exists msg,fence,first;split;[exact Al|exists owns;exact(conj Tables Own)]]. }
destruct Ready as(Live&h2&Lim2&At&Rows&Slot).
pose proof(proj1 At)as Ptr2;unfold Yn in Ptr2;rewrite H in Ptr2;injection Ptr2 as<-.
pose proof(fun p x w Vx Cx=>Yipk input ctxt s0 k en bo lower D U P(reached_trans _ _ _ _ _ _ Out UnderEn)Limit BoName p x w(reached_trans _ _ _ _ _ _ Visit Vx)Cx)as Clear.
destruct(YjJp input ctxt s0 k lower bo(Word rcs)u v rv target bs pl rows n arr tx log buf msg fence first D U P Root Run Cut Addr Site(conj Group Slot)Clear(conj(N.le_trans _ _ _ PlSp PlBs)G1)ltac:(lia) (proj1 Names)Msg)as(MsgV&Step).
destruct(YjJw input ctxt s0 k lower bs pl rows n bo arr tx log buf c dir floor msg fence first packet stop owns u v rv target D U P PlNib PlSp PlBs(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ UnderEn Visit)))Root Run Cut Room Base Addr Query Names Geo Sk ltac:(lia) (conj Reg Links))as(RegV&LinksV).
destruct(Step owns Tables)as(TablesV&Keep).
assert(Keys:forall g,List.In g(strlit "ws"::strlit "ts"::Yhh) ->FLOOKUP(globals v)g=FLOOKUP(globals u)g).
{ intros g In;pose proof credit_key_checks as Ck;rewrite List.forallb_forall in Ck;specialize(Ck g In);apply Bool.andb_true_iff in Ck as(Ca&Cb).
exact(Yap g _ Ca(credit_body,u)(proj1 Mu)Cb _ v Run). }
assert(Dec:forall g,List.In g Yhh ->FLOOKUP(globals v)g=FLOOKUP(globals u)g)by(intros;apply Keys;cbn;tauto).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct credit_heap_checks as(Ck1&Ck2&Ck3).
destruct(Yh2 _ u v(w2n hp)_(proj1 Mu)Ck1 Ck2 Ck3(ex_intro _ hp(conj H(conj(N.le_refl _)Lim1)))Run)as(top&Top&Span).
pose proof(YjJx u hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap At)as Above.
destruct(YjJu start u v hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor(w2n top)msg fence first owns)as(ReadyV&Back);try assumption.
- lia.
- split;[exact Live|exists hp;exact(conj Lim2(conj At(conj Rows Slot)))].
- apply Keys;now left.
- intros b len p R I;refine(Keep b len p(Region b len R)I(or_introl _));specialize(Above b len R);lia.
- intros p Lo End;refine(Keep _ _ p P88 _(or_intror(conj End Lo))).
destruct Lo as(Lo&_);assert(88<=w2n YG)by(vm_compute;discriminate).
unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
- exact(YenB v bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet)top Top(proj2 RegV)).
- constructor;first[assumption|lia].
- exact(proj1 Names).
- split;[exact ReadyV|split;[exact RegV|split;[exact LinksV|split]]].
+exists top;split;[exact Top|intros b len R;exact(Region b len(Back b len R))].
+destruct Names as(N1&N2);split;[|split;[|split]];try split;try(rewrite Dec by(cbn;tauto);assumption).
intros p w Hw;destruct(HeldAt p w Hw)as(b&len&In&W&L1&L2).
rewrite(Keep b len p In W(or_introl(conj L1 L2)));exact(Held p w Hw).
Qed.
End QIg.
Module Q5u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qai Qab Qan QQ QG QN QT Qaf Qac Qag Qln QuD Qdp.
Open Scope N_scope.
Import QZ Qcc.
Import Qiz QkD.
Import Qa8 Qau QaT Q2B QBs QGi Q3i.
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
Import Qaf Qah QeL QJ Qaq SiteTracker QU QG QQ QN QT QY Qai Qae.
Import Qcb QZ Qan Qag QbY Qak Qac Qcr Qc7 Qgn QaM Qab QXc.
Import QQz Qav QGi QaP QZy Qkp.
Import QOS QY1 Q1r QkD ProtectedGlobal Qcc.
Import QY3.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qau QeJ QBs QDo Q3h.
Import Qas QHR Q3t Qkf Qaj QbM Qbk Qbs Q2h QTy QnN Q4R Qh1 QRO Q4S Q3C Qa5 Q4I ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q Q2T QcB Qj5 QFe Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Import QRH.
Open Scope N_scope.
Import Q44 Q5b QEm Q42 Q1N Q4C QVJ Qdu Qbc QbA QIg Q3s.
Import panLang.
Import Qh1 QA4.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation credit_body:= (Yh guestFn_create_ether).
Local Abbreviation Ydk:=QrY.Ydk.
  Definition YjK0(p:prog 64):bool:=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "create_ether") |_=>false end.
Fixpoint before_credit(p:prog 64):option(prog 64):=if YjK0 p then Some p else if YtS p then None else match p with|Dec k _ _ b=>if bool_decide(k=strlit "sender")then None else before_credit b|DecCall k _ f _ b=>if negb(bool_decide(k=strlit "sender")) && (Y0o f||YUC f)then before_credit b else None|_=>None end.
Definition YjK1:prog 64:=match before_credit Yb4 with Some(Seq _(Seq _ q))=>q|_=>Skip end.
Definition sender_credit:=YipY[sender_operand;Yipu "gra"].
Definition YjK2:=YipY[Yipt;Yipu "tf"].
Definition YjK3:nat:=(length(YjJD Yb4)-length(YjJD YjK1))%nat.
Example credits_checked:before_credit Yb4=Some(Seq sender_credit(Seq YjK2 YjK1)) /\ before_loop_check YjK1=true/\ skipn YjK3(YjJD Yb4)=YjJD YjK1/\ forallb(YjJF(strlit "create_ether"))(YjJD YjK1)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjK4(start s t:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:YjJy start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->mapped s ->(forall a,memory t a=memory s a) ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k(strlit "heap_ptr"::strlit "ts"::strlit "ws"::Yhh) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->Ydk start w) ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held t.
Proof.
intros(Base&Room&Geo&KeyBo&KeyTx&BufLo&BufAl&BufHi&PlLow&PlBs&HeldAt)M Mem D B Keys World(Ready&Reg&Links& (hp&H&Region) &Names&BufG&Sk&Held).
pose proof Geo as(G1&G2&G3&G4&G5).
assert(Dec:forall g,List.In g Yhh ->FLOOKUP(globals t)g=FLOOKUP(globals s)g)by(intros;apply Keys;cbn;tauto).
pose proof Reg as((h1&o1&f1&w1&Ptr1&Al&Lim1&_) &_).
pose proof H as H0;unfold Yn in H,Ptr1;rewrite H in Ptr1;injection Ptr1 as<-.
assert(Ht:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact H).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact H0|exact Ht|exact Al|exact(conj(N.le_refl _)Lim1)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|intros;apply Mem]. }
assert(RegT:YbE t bs pl rows n bo arr tx log buf c dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg _ Room Fr _ _);[apply Base;right;auto|apply Dec|apply Dec];cbn;tauto. }
pose proof Ready as(Live&h2&Lim2&At&Rows&Slot).
pose proof(proj1 At)as Ptr2;unfold Yn in Ptr2;rewrite H in Ptr2;injection Ptr2 as<-.
destruct(YjJu start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor(w2n hp)msg fence first owns)as(ReadyT&Back);try assumption.
- lia.
- exact(conj(N.le_refl _)Lim1).
- apply Keys;cbn;tauto.
- intros;apply Mem.
- intros;apply Mem.
- exact(proj1 RegT).
- exact(Yd3 t bs tx msg fence first owns _(fun b len I=>Base b len(or_introl I)) (proj1 RegT)).
- exact(YenB t bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet)hp Ht(proj2 RegT)).
- constructor;first[assumption|lia].
- exact(proj1 Names).
- split;[exact ReadyT|split;[exact RegT|split;[exact(YuA s t bs tx msg fence first owns hp hp(proj1 Reg)Fr Links)|split]]].
+exists hp;split;[exact Ht|intros b len R;exact(Region b len(Back b len R))].
+destruct Names as(N1&N2);split;[|split;[|split]];try split;try(rewrite Dec by(cbn;tauto);assumption).
intros p v Hv;rewrite Mem;exact(Held p v Hv).
Qed.
  Definition YjK5:=strlit "heap_ptr"::strlit "ts"::strlit "ws"::strlit "be"::Yhh.
Example quiet_globals_checked:forallb(fun k=>forallb(Qag.entry_ok k YZE)(functions guestAst))YjK5=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjK6(s t:S)f args b ls sh r:mapped s ->Y0o f||YUC f=true ->QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) -> (forall a,memory t a=memory s a) /\forall k,List.In k YjK5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Quiet Enter Run;destruct(Y0o f)eqn:R.
- pose proof Enter as(vs&A&L&_);rewrite(proj1 M)in L.
pose proof(YdJR f R vs b ls sh L(set_locals ls(dec_clock s))t r(proj1 M)Run)as Data.
pose proof(f_equal fst Data:memory t=memory s)as W;pose proof(f_equal snd Data:globals t=globals s)as G.
split;intros;[now rewrite W|now rewrite G].
- cbn[orb]in Quiet;unfold YUC in Quiet;apply bool_decide_spec in Quiet;subst f.
pose proof(YeP YdJS YZE division_has_no_guest_stores s _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock s))in*;split.
+intros a;refine(YhE b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee s _ _ _ _ _(proj1 M)Enter)r t Run).
split;intros;exfalso;match goal with X:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex X)as Bad;discriminate Bad end.
+intros k In;pose proof quiet_globals_checked as Ck;rewrite List.forallb_forall in Ck;specialize(Ck k In).
exact(Yap k YZE Ck(b,en)(proj1 M)(YBv k YZE Ck s _ _ _ _ _(proj1 M)Enter eq_refl)r t Run).
Qed.
Lemma YjK7(start:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held target u q p s:caller_path YtS target u p s ->before_credit p=Some q ->YjJy start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->mapped s ->(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->Ydk start w) ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s ->exists s1,reached p s q s1/\caller_path YtS target u q s1/\mapped s1/\ (forall w,FLOOKUP(globals s1)(strlit "ws")=Some(ValWord w) ->Ydk start w) /\ settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s1/\ FLOOKUP(locals s1)(strlit "sender")=FLOOKUP(locals s)(strlit "sender") /\ FLOOKUP(globals s1)(strlit "be")=FLOOKUP(globals s)(strlit "be").
Proof.
intros Path First Order;revert First.
induction Path as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args r s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros First M World Set0.
- cbn[before_credit]in First.
exfalso;destruct target;try discriminate Mk;match type of Mk with YtS(Seq ?a _)=true=>destruct a end;try discriminate Mk.
cbn[before_credit YjK0]in First;repeat match type of First with context[if ?b then _ else _]=>destruct b end;discriminate First.
- cbn[before_credit YjK0]in First;rewrite Mk in First;destruct(bool_decide(k=strlit "sender"))eqn:K;[discriminate First|].
destruct(IH First)as(s1&At&Rest&M1&W1&Set1&Sn&Be1).
+exact M.
+exact World.
+exact(YjK4 start s(set_var k v s)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Order M(fun _=>eq_refl)eq_refl eq_refl(fun _ _=>eq_refl)World Set0).
+exists s1;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|eapply dec_run;eassumption]|exact At]|].
split;[exact Rest|split;[exact M1|split;[exact W1|split;[exact Set1|split;[|exact Be1]]]]].
rewrite Sn;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[|reflexivity].
exfalso;first[rewrite E in K|rewrite<-E in K];rewrite(proj2(bool_decide_spec _)eq_refl)in K;discriminate K.
- cbn[before_credit]in First;destruct(YjK0(Seq a b))eqn:Cp;[|rewrite Mk in First;discriminate First].
injection First as<-;exists s;split;[apply reached_root|split;[exact(after_seq _ _ _ _ _ _ _ Mk Ev Path)|auto]].
- cbn[before_credit YjK0]in First;rewrite Mk in First;destruct(bool_decide(k=strlit "sender"))eqn:K;[discriminate First|].
cbn[negb andb]in First;destruct(Y0o f||YUC f)eqn:Q;[|discriminate First].
destruct(YjK6 s mid f args pc ls rt _ M Q Enter Ev)as(Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&By&_&_&_&Co&_).
set(next:=set_var k v(set_locals(locals s)mid))in*.
assert(Mn:mapped next)by(split;[exact(eq_trans Co(proj1 M))|change(memaddrs mid=memaddrs s)in Dm;change(memaddrs next)with(memaddrs mid);rewrite Dm;exact(proj2 M)]).
destruct(IH First)as(s1&At&Rest&M1&W1&Set1&Sn&Be1).
+exact Mn.
+intros w W;apply World;rewrite<-W;symmetry;apply Keys;unfold YjK5;cbn;tauto.
+refine(YjK4 start s next bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Order M Mem Dm By _ World Set0).
intros g In;apply Keys;unfold YjK5;cbn[List.In]in In|-*;tauto.
+exists s1;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]|exact At]|].
split;[exact Rest|split;[exact M1|split;[exact W1|split;[exact Set1|split]]]].
*rewrite Sn;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[|reflexivity].
exfalso;first[rewrite E in K|rewrite<-E in K];rewrite(proj2(bool_decide_spec _)eq_refl)in K;discriminate K.
*rewrite Be1;apply Keys;unfold YjK5;cbn;tauto.
Qed.
  Lemma YjK8(start caller:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s u:mapped caller ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->Yb6 caller Yc1 Yc0 YG ->w2n bo+88<=w2n rcs ->YjJM caller arr raw stable rcs ->reached Yb4 caller YjK1 s ->YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->caller_path YtS(Seq YtC YBu)u YjK1 s ->YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs u.
Proof.
intros Mapped Order Front Scratch Array Sites0 Reach Ready Full.
set(ready:=YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs)in*.
set(P:=fun v:S=>mapped v/\ready v).
assert(Frame:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x y E(Mx&R);pose proof(f_equal(@code 64 _)E:code y=code x)as Co;pose proof(f_equal(@memaddrs 64 _)E:memaddrs y=memaddrs x)as Da.
split;[split;[rewrite Co;exact(proj1 Mx)|rewrite Da;exact(proj2 Mx)]|].
refine(YjJI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Order Front x y Mx _ Da(f_equal(@be 64 _)E)R).
exact(f_equal(fun z:S=>(memory z,globals z))E). }
assert(Data:forall x y:S,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->ready x ->ready y)by exact(YjJI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Order Front).
enough(Spine:spine_ok Yb4 caller ready YtS YjK1).
{ refine(proj2(YeYR Yb4 caller P Frame YtS _ u _ s Full Reach _(conj(path_mapped _ _ _ _ Mapped Reach)Ready))).
exact(YjJH Yb4 caller ready Mapped YtS YjK1 Spine). }
clear Frame P.
destruct credits_checked as(_&Check&Skip&NoEther).
assert(Sub:forall p,List.In p(YjJD YjK1) ->List.In p(YjJD Yb4)).
{ intros p In;rewrite<-Skip in In;rewrite<-(firstn_skipn YjK3(YjJD Yb4));apply in_or_app;now right. }
destruct loop_sites_checked as(Stores&Other).
apply YjJG;[exact Mapped|exact Data|exact Check| |].
- intros p In0 Leaf;pose proof(Sub p In0)as In;unfold YL4 in Leaf;destruct(YdJT p)eqn:Store in Leaf.
+assert(I:List.In p(filter YdJT(YjJD Yb4)))by(apply filter_In;auto).
rewrite Stores in I;apply in_app_or in I as[I|[<-|[<-|[]]]];[|eapply YjJN;eassumption|eapply YjJN;eassumption].
apply filter_In in I as(I&B);eapply YjJO;eassumption.
+change(arithmetic_read_only Y0o p=true)in Leaf;intros x r v At Live E Flow.
pose proof(YdD _ YdJR p Leaf x v r(YJ _ _(proj1 Mapped)_ _ At)E)as Dt.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Data x v(path_mapped _ _ _ _ Mapped At)Dt D B Live).
- intros p f args In0 Allow Here;pose proof(Sub p In0)as In;unfold Yiw6 in Allow;apply Bool.andb_true_iff in Allow as(Allow&NoPush).
unfold receipt_callee in Allow;destruct(Y0o f)eqn:R in Allow.
+intros x b ls rt r v At Live(vs&A&L&Tick)E Good.
pose proof(YJ _ _(proj1 Mapped)_ _ At)as Cu;rewrite Cu in L.
pose proof(YdJR f R vs b ls rt L(set_locals ls(dec_clock x))v r Cu E)as Dt.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Data x v(path_mapped _ _ _ _ Mapped At)Dt D B Live).
+destruct(YUC f)eqn:Div in Allow.
*unfold YUC in Div;apply bool_decide_spec in Div;subst f.
intros x b ls rt r v At Live Enter E Good;refine(YjJK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x v args b ls rt r _ Enter E Live);first[assumption|exact(path_mapped _ _ _ _ Mapped At)].
*change(YdJU f=true)in Allow;unfold YdJU in Allow;apply existsb_exists in Allow as(name&Mem&Eq).
apply bool_decide_spec in Eq;subst name.
rewrite forallb_forall in Other;specialize(Other p In);rewrite forallb_forall in NoEther;specialize(NoEther p In0).
cbn[receipt_writers List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[]]]]]].
-- exfalso;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate NoEther.
-- eapply YjJJ;eassumption.
-- eapply YjJL;eassumption.
-- discriminate NoPush.
-- exfalso;destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Other.
Qed.
  Lemma YjK9(s t:S)f args:mapped s ->evaluate(Call(Some(None,None))(strlit "create_ether")[f;args],s)=(None,t) ->exists ps rv v target,reached(Call(Some(None,None))(strlit "create_ether")[f;args])s credit_body(set_locals ps(dec_clock s)) /\ eval s f=Some(ValWord target) /\Ya(set_locals ps(dec_clock s))(strlit "addr")target/\ evaluate(credit_body,set_locals ps(dec_clock s))=(Some(panSem.Return rv),v) /\ Yj t=Yj v/\locals t=locals s/\ exists sh,QJ.entry_call s(strlit "create_ether")[f;args]credit_body ps sh.
Proof.
intros M Run.
destruct(Ydi s t None(strlit "create_ether")[f;args]Run)as(body&ps&sh&rv&v&Entry&CallRun&Frame&Loc).
pose proof Entry as(xs&Args&D&_).
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 M)Fn D)as ->.
destruct(Yipv s f args ps sh(fun key=>eval s f=Some(ValWord key)) (proj1 M)Entry(fun _ E=>E))as(key&Arg&Val).
exists ps,rv,v,key;split;[|exact(conj Val(conj Arg(conj CallRun(conj Frame(conj Loc(ex_intro _ sh Entry))))))].
eapply reached_child;[apply reached_root|eapply called_run;exact Entry].
Qed.
Lemma YjKA(start s t:S)bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:Yj t=Yj s ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s ->YjJy start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->mapped s ->(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->Ydk start w) ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held t.
Proof.
intros E Set0 Order M World.
pose proof(f_equal(fun z:S=>memory z)E:memory t=memory s)as W;pose proof(f_equal(fun z:S=>globals z)E:globals t=globals s)as G.
refine(YjK4 start s t bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Order M _(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)_ World Set0);intros;[now rewrite W|now rewrite G].
Qed.
Example fee_key_checks:forallb(fun g=>forallb(Qag.entry_ok g YdUE)(functions guestAst) &&keeps_key g YdUE credit_body) (strlit "be"::strlit "ws"::Yhh)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YjKB input ctxt s0 k lower out en caller cut env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yaf en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yaf en Yd4 caller ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut -> (forall w,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord w) ->Ydk start w) ->Yb6 caller Yc1 Yc0 YG ->w2n bo+88<=w2n rcs ->YjJM caller arr raw stable rcs ->YjJy start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held caller ->Ya caller(strlit "sender")sender ->credited bs owns sender ->FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->Yiw8 start caller bo arr pl rows n bs/\ QDo.Yiw5 start caller bo arr pl rows n bs.
Proof.
intros D start U P Out UnderEn Limit BoName Visit Run Cut World Scratch Array Sites Order Set0 Sender Sd Env Fee Fd.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ UnderEn Visit)))as Mapped.
pose proof Order as(_&_&Geo&KeyBo&_&_&_&_&PlLow&_).
pose proof Geo as(G1&G2&G3&G4&G5).
enough(All:forall s,caller_path YtS(Seq YtC Yhq8)s(YeiG false)caller ->YdS start s bs arr/\YjIT s bo arr pl rows n bs).
{ split.
- apply(YjIW start caller bo arr pl rows n bs Mapped ltac:(lia));intros s Path _;exact(proj2(All s Path)).
- intros s Path;destruct(All s Path)as(Live&Vectors).
destruct(YjIV s bo arr pl rows n bs(path_mapped _ _ _ _ Mapped(cut_path_reaches _ _ _ _ _ Path))ltac:(lia)Vectors)as(c0&raw0&stable0&read&hp&Pair&Ptr&Cover).
exists c0,raw0,stable0,read,hp;exact(conj Pair(conj Ptr(conj Live Cover))). }
intros s Path.
destruct checked_loop_prefix as(_&Replace).
pose proof(YhqA YtS(Seq YtC YBu)_ _ _ _ Path eq_refl _ Replace)as Full.
destruct credits_checked as(First&_).
destruct(YjK7 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held _ s _ _ caller Full First Order Mapped World Set0)as(s1&R1&Path1&M1&W1&Set1&Sn1&Be1).
inversion Path1;subst;try discriminate.
match goal with E:evaluate(sender_credit,_)=(None,?m),Q:caller_path _ _ _ _ ?m|- _=>rename m into s2,E into Ev1,Q into Path2 end.
inversion Path2;subst;try discriminate.
match goal with E:evaluate(YjK2,_)=(None,?m),Q:caller_path _ _ _ _ ?m|- _=>rename m into s3,E into Ev2,Q into Path3 end.
assert(Rs2:reached Yb4 caller(Seq YjK2 YjK1)s2)by(eapply reached_child;[exact R1|eapply seq_right_run;exact Ev1]).
assert(Rs3:reached Yb4 caller YjK1 s3)by(eapply reached_child;[exact Rs2|eapply seq_right_run;exact Ev2]).
  assert(Pay:forall f amount x y rest target,reached Yb4 caller(Seq(YipY[f;amount])rest)x ->evaluate(YipY[f;amount],x)=(None,y) ->(forall key,eval x f=Some(ValWord key) ->key=target) ->credited bs owns target -> (forall w,FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->Ydk start w) ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held x ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held y/\locals y=locals x/\ forall g,List.In g(strlit "be"::strlit "ws"::Yhh) ->FLOOKUP(globals y)g=FLOOKUP(globals x)g).
{ intros f amount x y rest target Rx Ev Arg Credited Wx Sx.
pose proof(path_mapped _ _ _ _ Mapped Rx)as Mx.
destruct(YjK9 x y f amount Mx Ev)as(ps&rv&v&t0&Child&Arg0&Addr&Body&Fr&Loc&sh&Entry).
pose proof(Arg _ Arg0);subst t0.
assert(Rb:reached Yb4 caller credit_body(set_locals ps(dec_clock x)))by(refine(reached_trans _ _ _ _ _ _ Rx(reached_trans _ _ _ _ _ _ _ Child));eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Real:reached Yd4 caller credit_body(set_locals ps(dec_clock x))).
{ refine(Y7j YJD Yd4 caller(YipY[f;amount])x _ _ _ ps sh _(conj eq_refl eq_refl)Entry).
eapply reached_child;[exact Rx|apply seq_left_run]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ Rb Run Body)as Tv.
assert(Se:settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held(set_locals ps(dec_clock x)))by exact(YjKA start x(set_locals ps(dec_clock x))bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held eq_refl Sx Order Mx Wx).
pose proof(YjJz input ctxt s0 k lower out en _ v rv target bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held D U P Out UnderEn Limit BoName(reached_trans _ _ _ _ _ _ Visit Real)Order Wx Addr Credited Body ltac:(lia)Se)as Sv.
assert(Keys:forall g,List.In g(strlit "be"::strlit "ws"::Yhh) ->FLOOKUP(globals v)g=FLOOKUP(globals x)g).
{ intros g In;pose proof fee_key_checks as Ck;rewrite List.forallb_forall in Ck;specialize(Ck g In);apply Bool.andb_true_iff in Ck as(Ca&Cb).
exact(Yap g _ Ca(credit_body,set_locals ps(dec_clock x))(proj1 Mx)Cb _ v Body). }
assert(Mv:mapped v)by(destruct(evaluate_invariants _ _ _ _ Body)as(Dv&_&_&_&_&_&Cv&_);split;[rewrite Cv;exact(proj1 Mx)|rewrite Dv;exact(proj2 Mx)]).
split;[|split;[exact Loc|]].
- refine(YjKA start v y bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Fr Sv Order Mv _).
intros w W;apply Wx;rewrite<-W;symmetry;apply Keys;cbn;tauto.
- intros g In;rewrite(f_equal(fun z:S=>globals z)Fr:globals y=globals v);exact(Keys g In). }
destruct(Pay sender_operand _ s1 s2 _ sender R1 Ev1 ltac:(intros key K;cbn in K;rewrite Sn1 in K;unfold Ya in Sender;rewrite Sender in K;now injection K)Sd W1 Set1)as(Set2&Loc2&Keys2).
assert(W2:forall w,FLOOKUP(globals s2)(strlit "ws")=Some(ValWord w) ->Ydk start w)by(intros w W;apply W1;rewrite<-W;symmetry;apply Keys2;cbn;tauto).
assert(FeeArg:forall key,eval s2 Yipt=Some(ValWord key) ->key=fee).
{ assert(Be2:FLOOKUP(globals s2)(strlit "be")=Some(ValWord env))by(rewrite Keys2 by(now left);rewrite Be1;exact Env).
pose proof Set2 as(_&_&_&_&_&_&_&Held);pose proof(Held _ _ Fee)as Cell.
intros key Eval;destruct(YcO6 s2(strlit "be")32 _ Eval)as(holder&w&G&_&Read&Eq).
rewrite Be2 in G;injection G as<-;injection Eq as<-.
unfold Yl in Read;rewrite Cell in Read;now injection Read. }
destruct(Pay Yipt _ s2 s3 _ fee Rs2 Ev2 FeeArg Fd W2 Set2)as(Set3&_&_).
pose proof(YjK8 start caller bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s3 s Mapped ltac:(lia) (proj1 PlLow)Scratch Array Sites Rs3(proj1 Set3)Path3)as(Live&hp&_&V&_).
split;[exact Live|].
exact(YjIz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V).
Qed.
End Q5u.
Module Q5H.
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
Import list.
Import extra.
Import SourceSemantics Parameters.
Import Qbr Qpa Qx6 QT Qag Qaw QYJ Qav QaW Qah Qc7 Qa7 QaxN Qbg Qbp QaY QcT QQ Qac Qaf Qaq QJ QgN QaS QbF QbP QaxM Qks QN QG QlJ Qdm Qae Qak QaA Qar Qao7 Qau QaX Qab Qa8 Qcm0 QBe QsE.
Import panLang.
Import QhU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Example state_key_marks:forallb(YaF YXE Y3P)(functions guestAst)=true/\ forallb(YaF YXE writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YjKC {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YSG,s)=(None,t) ->reached YFh t p u ->YXE p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeIy s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yai _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(YnQ YFh t(w2n key+128)Ct _ YXE(proj2 state_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YjKD {F} p q(e u:state 64 F)target:YXE(Seq p q)=false ->code e=Yi ->excludes_site YXE Y3P p=true ->YXE target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Off C Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[rewrite Off in Mark;discriminate Mark|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 state_key_marks)_ _ _ _ C Check Tail)as No;rewrite No in Mark;discriminate Mark|eauto].
Qed.
Lemma YjKE {F} xs(e u:state 64 F)p:forallb(fun a=>negb(YXE(Seq a Skip)) && (excludes_site YXE Y3P a&&arena_check YAd a))xs=true ->mapped e ->YZ e ->YXE p=true ->reached(YRP xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals(YUj e(List.app xs[YSG])))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YjKD YSG YFh e u p ltac:(vm_compute;reflexivity)(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YjKC e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YUj;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[Off0 H];apply andb_true_iff in H as[No Good].
assert(Off:YXE(Seq a(YRP rest))=false)by(apply Bool.negb_true_iff in Off0;exact Off0).
destruct(YjKD a(YRP rest)e u p Off(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(Yv0 YAd YJO _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YUj;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem YjKF {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YXE p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y74 start))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(E& <-)|(q&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgB(YRP YeJ0))en p u)in Tail.
destruct(YjKD YgB _ en u p ltac:(vm_compute;reflexivity)(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YjKE YeJ0 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yy4 en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y74,YUj;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
  Theorem YjKG input ctxt s0 k st w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->FLOOKUP(globals st)(strlit "ws")=Some(ValWord w) ->YNI start w.
Proof.
intros D start Site World.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:YeH<>discard "state_init" YFR)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
pose proof(YJ _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(Ykz _ _ _ _ Returned). }
destruct(Ydsc(set_locals ls(dec_clock pre))last v(path_mapped _ _ _ _ M At) (YbLU input ctxt s0 k D _ At)Run)as(hp&ws&bs&item&Ptr&Bound&Low&Named&Older&Incoming&Own).
pose proof(proj1 Own)as Name;cbn[set_kvar set_globals set_locals globals]in World,Name.
rewrite World in Name;injection Name as<-.
destruct(YjKF start(set_locals ls(dec_clock pre)) (Yh guestFn_state_init)M(Yac _ _ _ D)eq_refl At)as(key&_&_&Key&_& (hq&Hq&Room)).
unfold Yn in Incoming;rewrite Incoming in Hq;injection Hq as<-.
intros kb Kb;rewrite Key in Kb;injection Kb as<-;exact(proj1 Room).
Qed.
Theorem YjKH input ctxt s0 k p(x:state 64 HostMemory.HostMemory)w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yfu Yea ProofBatch0087.QsE.Y3O ProofBatch0087.QsE.Yfhz p=false ->reached QG.entry_call start p x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->QrY.Ydk start w.
Proof.
intros D start Cut At W.
destruct(world_order input ctxt s0 k p x w D Cut At W)as(Sp&_& (digits&Dg&DgRoom) &nib&Nb&NbRoom).
split;[exact Sp|split;[|split]].
- intros b B;fold start in Nb;rewrite B in Nb;injection Nb as<-;exact NbRoom.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Cut At)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ _ _ _(YJ _ _(proj1 M)_ _ Init) (proj2 ws_pointer_after_init)Path))in W.
exact(YjKG input ctxt s0 k st w D Init W).
- intros d Hd;unfold Yn in Hd,Dg;fold start in Dg;rewrite Hd in Dg;injection Dg as<-;exact DgRoom.
Qed.
End Q5H.
Module Q5R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qaw QaJ Qai Qab QQ QG QN QT Qac Qln QuD.
Open Scope N_scope.
Import QZ.
Import Qiz QkD.
Import Qa8 Qau QaT Q2B QBs Q3i.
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
Import Qah QeL QnM QJ SiteTracker QU QG QQ QN QT QY Qaw Qai.
Import Qcb QZ QbY Qak Qac Qc7 Qgn QaM Qab QXc.
Import QaP.
Import QY1 QkD ProtectedGlobal Qbv.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b QEm QVJ Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Q5H QGA Q3N QzG Qp9 QE2 Qd8.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YjKI(start first site ret:S)out bo arr raw stable rcs:mapped start ->reached QG.entry_call start YcQ site ->mapped ret ->Yob start first bo arr ->Yl first bo 32=Word rcs -> (forall pub count,reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->YjJM(set_var(strlit "out")(ValWord out)(set_locals(locals site)ret))arr raw stable rcs.
Proof.
intros M Site Mr(pub&count&txs&rcs0&Pub&Count& (_&_&_&Fields) &_&_&End)Cell RawEnd StEnd high u At.
assert(rcs0=rcs).
{ destruct(Fields 32 rcs0 ltac:(cbn;tauto))as(_&_&E);unfold Yl in E,Cell;rewrite Cell in E;now injection E. }
subst rcs0.
destruct(Yh81 high start site ret u out M(proj1 Mr)Site At)as(pub2&n2&j&Pub2&N2&Id&_&Lt).
pose proof(YehN start pub2 pub(proj1 M)Pub2 Pub)as ->.
unfold Ya in N2,Count;rewrite Count in N2;injection N2 as<-.
specialize(RawEnd pub count Pub Count);exists j;split;[exact Id|lia].
Qed.
  Theorem YjKJ input ctxt s0 k lower out0 en caller cut b env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out0 ->reached Yas out0 Yaf en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yaf en Yd4 caller ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->Yob start b bo arr ->Yl b bo 32=Word rcs -> (forall pub count,reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->YjJy start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held caller ->Ya caller(strlit "sender")sender ->credited bs owns sender ->FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->Yiw8 start caller bo arr pl rows n bs/\ QDo.Yiw5 start caller bo arr pl rows n bs.
Proof.
intros D start U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Order Set0 Sender Sd Env Fee Fd.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Under)as Root.
pose proof(evaluate_clock _ _ _ _ Run)as Tc.
pose proof(Yay _ _ _ _ Msg)as Te.
destruct(Yiq0 start en caller lower M0 Root Msg ltac:(lia))as(site&ls&ret&val&Site&TimeS&Enter&Body&TimeR&Eq).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as RootS.
assert(Re:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RootS|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M0 Re)as Me.
destruct(Yza _ ret val(proj1 Me)Body)as(out& -> &_).
pose proof(YdUJ start _ ret out M0(Yac _ _ _ D)Re Body)as(_&Scratch).
assert(Mr:mapped ret)by(destruct(evaluate_invariants _ _ _ _ Body)as(Dv&_&_&_&_&_&Cv&_);split;[rewrite Cv;exact(proj1 Me)|rewrite Dv;exact(proj2 Me)]).
assert(Array:w2n bo+88<=w2n rcs).
{ destruct Seed as(pub&count&txs&rcs0&_&_& (_&_&_&Fields) &A1&A2&_).
destruct(Fields 32 rcs0 ltac:(cbn;tauto))as(_&_&E);unfold Yl in E,Cell;rewrite Cell in E;injection E as<-;lia. }
refine(YjKB input ctxt s0 k lower out0 en caller cut env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held D U P Out Under _ BoName Msg Run Cut _ _ Array _ Order Set0 Sender Sd Env Fee Fd).
- lia.
- intros w W;refine(YjKH input ctxt s0 k Yd4 caller w D _(reached_trans _ _ _ _ _ _ Root Msg)W);vm_compute;reflexivity.
- rewrite Eq;exact Scratch.
- rewrite Eq;exact(YjKI start b site ret out bo arr raw stable rcs M0 RootS Mr Seed Cell RawEnd StEnd).
Qed.
End Q5R.
Module Q3R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QZ QT Qca Qa2 Qmm QU QwB Qaw QbU Qbj Qkx QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm Qlh QFJ QhN QKn QUE Qd7 QJ QaV Qab Qaj QVI QCG QyO QO1 QcB Qkq QOn Qr7 Qfr Qj5 QbS Qfv QY QaQ QRx QN QG Qeo Qae Qbs Qba Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjKK {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) :=forall after last frame packet stop,let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yihi after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->forall p en r z, (Y6l after p en frame r \/p=YkP/\~YBm en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\ ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->registered z ->Yaw en ->Yaw z.
Theorem YjKL input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->base fence(w2n first-w2n fence) ->Yfnj start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjKK start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->Yihj start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros D start U P Slab Writers Sites after last frame packet stop owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA Final Links.
specialize(Sites after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA).
destruct ContextA as(Scan&Pl&Bo&ArrTx&Recipient&FreeHead).
specialize(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init).
set(Good:=fun s=>registered s/\Yaw s).
assert(Initial:Good after)by exact(conj Init Links).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycm _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yj t=Yj s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(Ygz s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
exact(Ycc s t Fm W). }
assert(Heap:forall s t h,registered s ->table_heap_frame s t h h ->Yaw s ->Yaw t).
{ intros s t h(Tables&_) [H T A S B G Dom Byte Keep].
pose proof Tables as(hp&os&fs&ws0&Ptr&_&_&_&_&_&Low&High&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
refine(Yf1j s t bs tx msg fence first h h owns h 0 Tables H T(N.le_refl _)ltac:(lia) (or_intror eq_refl)B G Dom Byte _).
intros x Bound _;exact(Keep x Bound). }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|exact(Heap s t hp(conj Group Cat)Fr W)]. }
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->Good post ->Yaw last).
{ intros post To Ev Active(Reg&W).
destruct(YfnG input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ D U' P' (reached_trans _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as ToLaunch.
assert(L:Yaw en)by exact(Ycc launch en In(Heap post launch h Reg HF W)).
assert(Time:lower<=clock mid).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ ToLaunch Entry))as A.
rewrite Run,InitRun in A;cbn[snd]in A;lia. }
assert(Gmid:Good mid).
{ destruct(classic(Ykr en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YeDj en mid frame rec rv hp YrX handler_catalog_keys ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed&K).
split;[|exact(Heap en mid hp RegEn Framed L)].
refine(Yhr en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me RegEn Owned Room Framed _ _);apply K;cbn;tauto.
- pose proof(reached_trans _ _ _ _ _ _ ToLaunch Entry)as Start.
assert(K:Y6l after(Yh guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
pose proof(proj1(proj1(Writers _ _ _ _(or_introl K)Start InitRun Time RegEn)))as R.
split;[exact R|exact(Sites _ en _ mid(or_introl K)Start InitRun Time RegEn R L)]. }
destruct Gmid as(Rm&Lm).
apply(Ycc finish last Fend).
exact(Sites driver head(Some(panSem.Return out))finish(or_introl(or_intror(conj(or_introl eq_refl)(ex_intro _ out eq_refl)))) (reached_trans _ _ _ _ _ _ ToLaunch Head)Drive T(Ygz mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fh Rm) (Ygz last finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Fend)Final) (Ycc mid head Fh Lm)). }
pose proof(proj1(proj2 Layout))as Active.
destruct(YfnP after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(Move after post Ma Same(YbJ _ _ _ _ At)(Qbj.reached_byte_order _ _ _ _ At)Initial).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
pose proof(YaP _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(K:Y6l after Ya1 depth frame(YdN raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
pose proof(proj1(proj1(Writers _ _ _ _(or_introl K)Depth Body ltac:(lia) (proj1 Gd))))as R.
pose proof(conj R(Sites _ depth _ finish(or_introl K)Depth Body ltac:(lia) (proj1 Gd)R(proj2 Gd)))as Gf.
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
pose proof(YaP _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(Live:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
apply(Ycc done last End).
destruct(classic(YBm handler))as[Match|No].
{ refine(Yihb start handler done lower frame msg _ bs tx fence first owns M(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Entry)_(proj1 Layout)Live N Match Handler(or_introl Slab) (proj1 RegH)WordsH).
pose proof(evaluate_clock _ _ _ _ Handler);lia. }
assert(Auth:~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:Yd9 frame)by(apply Ylv;rewrite<-(proj2 Md);apply(Ycn depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd85 depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact(proj1(proj2 Layout))|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
assert(SlabOwned:owns fence(w2n first-w2n fence))by(left;exact Slab).
pose proof(Yzg after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte SlabOwned Scan)as Sd.
pose proof(proj2(Writers _ _ _ _(or_introl K)Depth Body ltac:(lia)(proj1 Gd))eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(Yzg finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YI _ _ _ _ Body Md) (f_equal(@memory _ _)Same) (f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)SlabOwned Sf)as Sh.
exact(Sites _ handler _ done(or_intror(conj eq_refl(conj No(conj Live(conj N(conj Sh(conj Auth eq_refl)))))))Entry Handler ltac:(lia)RegH(Ygz last done _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym End)Final)WordsH).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
End Q3R.
Module QYR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ Qmm QU QbU Qkx QaG Qg8 Qdg QfG QyC Qlh QFJ QJ QCG Q3R QO1 Qfr Qj5 Qfv QaQ QN QG Qeo Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjKM {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) :=forall after last frame packet stop,let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yihi after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->forall p en r z, (Y6l after p en frame r \/p=YkP/\~YBm en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\ ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en -> (registered z/\forall a,watch a ->memory z a=memory en a) /\ (p=Ya1 ->(exists v,r=YdN true v) ->scan en ->scan z) /\ (Yaw en ->Yaw z).
Theorem YjKN {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:YjKM start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->Yfnj start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch/\ YjKK start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros Joint;split.
- unfold Yfnj,Yfni;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init p en r z Kind To Ev Time Reg.
destruct(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init(conj Scan(conj Pl(conj Bo(conj ArrTx(conj Recipient FreeHead)))))p en r z Kind To Ev Time Reg)as(Returned&Raise&_).
exact(conj Returned Raise).
- unfold YjKK;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA p en r z Kind To Ev Time Reg _.
exact(proj2(proj2(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA p en r z Kind To Ev Time Reg))).
Qed.
End QYR.
Module Q3D.
Import Qya.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qas QT QU QPT QbU Qan Qkx Qai QJ QJ5 QYN Qj5 QaQ QN QG Qd3 Qco QZI QQ Qah Qac Qb3p Qb3o Qhp QhG Qb3n QY Qaf Qaa Qb4C QcB Qat Qcky QSj Qdv.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YjKO msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(bridge:state 64 F->word 64->word 64->Prop):=forall en mid val packet stop,let child:=Yh guestFn_process_create_message in let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in Ya en(strlit "msg")msg ->bridge en packet stop ->Yiam en msg base ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->registered mid ->Yaw en ->Yqx en bs pl rows n bo arr tx log buf msg fence first ->Yaw mid.
End Creation.
Theorem YjKP input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)watch(seed:state 64 HostMemory.HostMemory->word 64->word 64->Prop)bridge:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) -> (forall en packet stop,seed en packet stop ->Y3l en bs tx msg fence first(Yaj base packet stop) /\YbF en log/\Yyl en msg) ->YjKO start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch bridge ->Yiao start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch seed bridge.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Included Seed Steps en mid child val packet stop owns registered Kind Origin Root Run Time Room Fit Before Init Final Links Al Bag.
destruct Kind as[(-> &Entry)|(-> &Named&Bridge)].
- destruct(Seed en packet stop Entry)as(OperandSeed&Journal&Placement).
pose proof OperandSeed as((key&extra&Addr&Gr&Operand) &_).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Protect:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply Yo;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop x len ->wide x len)by(intros x len[R|R];left;[left;now apply Included|now right]).
assert(Out:Yaw mid/\YbE mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ forall q,q=a ->memory mid q=memory en q).
{ refine(YiMJ _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val(fun q=>q=a)D U P Nib Sponge Pl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Run Time Room Sub ltac:(intros q ->;lia)_(YiML _(or_introl eq_refl)en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)ltac:(apply Protect;left;left;left;auto)ltac:(apply Protect;left;right;auto)Addr Operand) (conj Gr(proj2 Init))Links).
split.
- refine(Y9O _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root)Sub _(ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold YC;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros q ->;pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YkF x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YEN x z a v C);[|exact Ev].
apply(YE0 input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
split;[exact(proj1 Out)|intro E;split;[exact(Yian en mid msg base(proj2(proj2 Out)a eq_refl)Al)|]].
destruct Bag as(world&kb&X&Old);exists world,kb,X.
exact(Yiue input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X D Origin U P Run Time ltac:(lia)Links Journal OperandSeed Placement Old).
- split;[exact(Steps en mid val packet stop Named Bridge Al Origin Root Run Time Room Fit Before Init Final Links Bag)|intro E;discriminate E].
Qed.
End Q3D.
Module QcsG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ Qas QT Qdv QIv QAI QaU QQ QcU Qac QdK Qaq QJ Qb98 QcB QN Qak Qada Qco Qui.
Open Scope N_scope.
Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Definition YjKQ:=forall q args s ls rt rv z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args undo ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->reg call owns ->Yaw call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->exists address,YsU call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first.
Theorem YjKR:mapped entry ->YbX bs tx log bo arr floor ->YjKQ ->forall q args s body ls rt r z,reached creation_body entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reg call owns ->Yaw call ->Yaw z/\YkQ call z.
Proof.
intros M Bounds Live.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R Links.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcN s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCj call z rv Eq Ev)as ->.
exact(conj(Ycc call(empty_locals call)eq_refl Links)(Ynr _ _ eq_refl)).
- destruct(Live q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(address&Seed).
exact(Yf28 call z bs pl rows count bo arr tx log buf address msg fence first floor rv Ms Links Bounds Seed Ev).
Qed.
End Writers.
End QcsG.
Module QcsH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qdw QhU QeP QT Qag QaW Qah Qbg QQ Qac Qaf QsE QJ QbX Qfp QY QN QG QbAj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YjKS {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb X:Yjn s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjn s bs pl rows n bo arr tx log buf msg fence first ws kb(fun _ _=>False).
Proof.
intros(R&item&address&L&Place&Gap&J&_&Rows&Sep).
split;[exact(Yex s bs tx msg fence first _ X R(fun _ _ E=>False_rect _ E))|].
exists item,address,L;refine(conj Place(conj Gap(conj J(conj _(conj Rows _))))).
- intros b len E;contradiction.
- intros q I b len c k[E|Cell]Seg;[contradiction|exact(Sep q I b len c k(or_intror Cell)Seg)].
Qed.
Lemma YjKT input ctxt s0 k s t ret bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_start)s ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yjn s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ya6 start ws.
Proof.
intros D start Root Run(_&item&address&L& (_& (hp&_&_&_&_& (Ws&_)) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YVt s t ret(proj1(path_mapped _ _ _ _ M Root))Run)as(en&z&before&last&Entry&C0&At&_).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Pro.
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Qdw.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
assert(Name:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws))by(rewrite(f_equal globals Entry:globals en=globals s);exact Ws).
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ st _ en C(proj2 ws_pointer_after_init)Path))in Name.
destruct(Y72 input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Name in Other;injection Other as<-;exact Work.
Qed.
End QcsH.
Module QcsI.
Import Base Classical.
Import words.
Import panSem.
Import QaC QeP QZ QcS5 QT1 QcPf QaQ Qdf QlS Qay Qco.
Open Scope N_scope.
Lemma YjKU {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:Y7 s bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->w2n(YD bs)+59<=w2n tx ->Yaw s ->YiMQ s msg fence owns ->Ybu s bs pl rows n bo arr tx log builder msg fence first/\ exists sender recipient,Yl s msg 16=Word sender/\Yl s msg 32=Word recipient/\ YhQ s bs tx msg fence first sender/\YhQ s bs tx msg fence first recipient.
Proof.
intros R Sub Gap Links(_&_& (dst&To&Query) &Place&src&FromCell&_&Align&Owned).
split.
- pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
pose proof(YvB s bs pl rows n bo arr tx log builder msg fence first(Yex s bs tx msg fence first _ owns R Sub)Links Gap)as Ix.
exact(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Rows))).
- exists src,dst;refine(conj FromCell(conj To(conj(conj Align(ex_intro _ owns(conj R Owned)))_))).
destruct(Place dst To)as(Al&Low).
destruct(Y6a s bs tx msg fence first owns dst R Al Low Query)as(A&_&Held).
exact(conj A Held).
Qed.
End QcsI.
Module QcsJ.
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
Import HostMemory.
Import Qxj Qag Qa2 Qhy QaE QT QQ ProtectedGlobal Qcao Qfp Qs4 Qpf QN Qbs.
Import QU4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Example exception_storage:forallb(fun k=>call_global_check k(preserves_key k 5)Yns)Yrt=true.
Proof. vm_compute;reflexivity. Qed.
Section Storage.
Context(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation B:=(fun x:T=>Yjn x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YjKV:YihJ B.
Proof.
split.
- intros x y Same Dom Byte.
apply(YAv x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After).
exact(conj(f_equal snd Same)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Same)))).
- intros x y hp q r M[Ptr Stop Al Span Bs Ts Dom Byte Keep]Kind Run Old.
refine(YiS2 x y hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Stop Al Span Dom Byte _ Before After(fun a _=>Keep a)Old).
intros k I;destruct Kind as[->|G];[|now rewrite G].
exact(YbN k _(YbK k 5)Yns(proj1(forallb_forall _ _)exception_storage k I)x y _(proj1 M)Run).
Qed.
Lemma YjKW x ls z h top value:let en:=set_locals ls(dec_clock x)in mapped en ->evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return value),z) ->table_heap_frame en z h top ->B x ->B z.
Proof.
intros en M Run[Ptr Stop Al Span Bs Ts Dom Byte Keep]Old.
refine(YiS2 x z h top bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Stop Al Span Dom Byte _ Before After(fun a _=>Keep a)Old).
intros k I.
pose proof(proj1(forallb_forall _ _)storage_global_check k I)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C H].
exact(Yap _ _ C(Yh guestFn_emit_transfer_log,en)(proj1 M)H _ _ Run).
Qed.
End Storage.
End QcsJ.
Module QcsK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas QZ QT Qdv QcHN QbU QiS Qan QaE Qai QJ QcS5 Q5S QbFp QcB QOn Qj5 QN QG Qd3 QclB Qcao Qco Qao.
Import HostMemory.
Import QeP Qb3 QclC Qmq QcsI QcsJ Qfp QKt Qaj Qab QY QbX Qay Qdf QlS QdC QaG QjE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YjKX input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret world kb(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let startup:=Yh guestFn_frame_start in let reg:=fun u=>YbE u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower startup s msg packet ->reached QG.entry_call start startup s ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YiMQ s msg fence owns ->YfnE s child ->Yl s child 112=Word msg ->YbX bs tx log bo arr floor -> (forall en,reached startup s(Yh guestFn_move_ether)en ->YbF en log) -> (exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w/\w2n rec+104<=w2n child/\Yhw s child(rec+n2w 103)%w) ->commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->Yaw s ->w2n(YD bs)+59<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ya6 start world ->(forall b len,X b len ->owns b len) ->let Inv:=fun y=>Yjn y bs pl rows n bo arr tx log buf msg fence first world kb X in Inv s ->reg t/\Yaw t/\Inv t/\ (forall a,Yiut msg fence a \/Yiuu child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links Bound J Work SubX Inv Old.
pose proof Geo as(Before&LT&BA&AT&_).
assert(After:w2n log+YP<=w2n tx)by lia.
refine(Yiux input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links Inv(YjKV bs pl rows n bo arr tx log buf msg fence first world kb X Before After)Old _).
split;[|exact(YjKW bs pl rows n bo arr tx log buf msg fence first world kb X Before After)].
intros p To E Time site args x body ls rt r z Here Visit Enter Call Flow End.
destruct(YjKU s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns(proj1 R) (fun b len K=>Sub _ _(or_introl K))Bound Links Fields)as(Init&sender&dst&FromCell&ToCell&Src&Dst).
destruct(evaluate(prologue,p))as[o last]eqn:Body;cbn[snd]in Time.
assert(Cells:forall q i,Yl p q i=Yl s q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory s)).
assert(G:globals p=globals s)by exact(f_equal globals E).
pose proof(Ya4 s p bs tx msg fence first E)as Pass.
refine(proj1(YiQb bs pl rows n bo arr tx log buf msg fence first world kb X p z(YiQc s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Old)_)).
intros tag Seed.
exact(YiVx tag buf world X kb input ctxt s0 k lower p o last child msg bs pl rows n bo arr tx log msg fence first sender dst D U P(reached_trans _ _ _ _ _ _ Root To)Work Seed Body Time ltac:(unfold YF;rewrite G;exact(proj1 Geometry)) (proj1(proj2 Geometry)) (eq_trans(Cells _ _)Link) (Yef s p _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Init)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)FromCell) (eq_trans(Cells _ _)ToCell) (or_intror(Yoh s p _ _ _ _ _ _ Pass Src)) (or_intror(Yoh s p _ _ _ _ _ _ Pass Dst))site x args body ls rt Visit Here Enter r z Call Flow(Yex z bs tx msg fence first X owns End SubX)).
Qed.
End QcsK.
Module QcsL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import QhU QgL Qas QT Qag QU Qan Qah Qa7 QaE Qno Qd1 QQ QcY Qbv Qai Qaf QJ QbX QT1 QclI Qagk Qfp Qj5 QY Qks QaQ QN QG Qay Qco Qjb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YjKY input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb key packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower(Yh guestFn_get_pre_state_account)s msg packet ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->Yaw s ->Ycj s bs tx msg fence first key ->Ya s(strlit "addr")key ->Y7 t bs tx msg fence first(fun _ _=>False) ->Yjn s bs pl rows n bo arr tx log buf msg fence first ws kb(fun _ _=>False) ->Yjn t bs pl rows n bo arr tx log buf msg fence first ws kb(fun _ _=>False).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Before After Sponge Gap Links Key Name RT(_&item&address&L&Place&Gaps&J&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YdUV start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached YeH st p u ->FLOOKUP(globals u)YaG=FLOOKUP(globals(YcJ start))YaG).
{ intros p u Route.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y5L input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y72 input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof(YvB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links Gap)as Ix.
destruct(YlY s bs tx msg fence first key Key(proj2(proj2 Ix)))as(Tx&Bl).
destruct(YivE input ctxt s0 k lower YeH st s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)L key ret ws item kb D Origin M Init Path U P(conj Place Rows)Before After Sponge Work Tx Bl Name Run Time)as(PlaceT&RowsT).
split;[exact RT|exists item,address,L;auto 8].
Qed.
End QcsL.
Module QcsM.
Import Qya QjB QhM Qb6 Qb1 QSj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QZ QT Qca Qa2 Qmm QU QwB Qaw Qbj QaG Qah QaM QQ QcU QaH QdV QfG Qac Qai Qbm QFJ QhN QJ QaV Qab Qaj QclA QVI QFe QO1 QcB Qkq QOn Qj5 QbS Qfv QY QRx QN QG Qeo Qae Qbs Qba Qco QcS5 QxQ QcHR QYN QZI Qd3 Qan QaC QbU Qas QcGs Qat Qja QclE QclF Qb0 QbKQ QclD Qaa QcHT QiS QcH4 QaEv QcQ Q5S QcHH QclC Qdv Qka Qej QNs Qbo5 QR9 Qlr Qb5 Qcn QbFq Qb6L Qb6H QcS7 Qgu Qok QcSD QcGp QcS6 QbFp QcH8 Qa3 Qjx Qay QMD QhP Qpi QcO QqY Qfp QcTj QcsH QcsK Qmq QaE QcsL QclK QcPf QeP Qs4 Qpf QU4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Creation.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
Local Abbreviation linked s:=(reg s/\Yaw s).
Definition YjKZ(start:state 64 F):=forall s ls rt child z,caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->reached creation_body entry Yfp s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Yco ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Yco,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->forall after last hp,table_heap_frame call after hp hp ->reached creation_body entry YaA after ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")child ->Ya after(strlit "msg")msg ->opened_child_layout after child ->YmY after child ->Yl after child 112=panSem.Word msg ->Ydu after child msg ->linked after ->YiMQ after msg fence owns -> (forall x rv y,reached YaA after driver x ->evaluate(driver,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->linked x ->reg y ->Ycr x -> ~YA2 x ->~YBJ x ->YiXV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start x lower).
End Creation.
Theorem YjKa input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)(seen:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->owns packet(w2n stop-w2n packet) ->owns fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall st,caller_path(YoX(strlit "process_message"))Yfp st creation_body entry ->lower<=clock st ->commit_rows st tx fence) ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor ->YbF entry log ->mapped entry ->YhoF entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen ->YiMW entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ->YGf entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns creation_body -> (forall u world kb X,caller_path(YoX(strlit "process_message"))Yfp u creation_body entry ->lower<=clock u ->Yjn entry bs pl rows n bo arr tx log buf msg fence first world kb X ->Yjn u bs pl rows n bo arr tx log buf msg fence first world kb X) -> (exists world kb X,Yjn entry bs pl rows n bo arr tx log buf msg fence first world kb X) ->YjKZ entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ->Yiuo entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start.
Proof.
intros D start U P SeedHeads Owned Slab Room Digit Nib Sponge Bl Floor Arr Sub RouteRows KeyEnd Geo Journal Me0 SaveRestore LiveRestore Publish ToSite StartBag All site ls rt frame mid Path SitePath Enter call Arg ECall TimeCall Pre after last cap OpenFrame OpenGlobals InsideTail Origin Root Run Cut Cur Child Named Layout Saved Link Handle Initial Final Fields.
pose proof(All site ls rt frame mid Path SitePath Enter Arg ECall TimeCall Pre after last cap OpenFrame InsideTail Origin Root Run Cut Cur Child Named Layout Saved Link Handle Initial Fields)as DriveLinks.
set(registered:=fun st:state 64 HostMemory.HostMemory=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
set(Good:=fun st=>registered st/\Yaw st).
destruct Initial as(Init&Links);assert(Initial:Good after)by exact(conj Init Links).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycm _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yj t=Yj s ->Good s ->Good t).
{ intros u t Fm[Reg W];split;[exact(Ygz u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
exact(Ycc u t Fm W). }
assert(Heap:forall s t h,registered s ->table_heap_frame s t h h ->Yaw s ->Yaw t).
{ intros u t h(Tables&_)Fm;exact(YuA u t bs tx msg fence first owns h h Tables Fm). }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros u t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory u)as Mem;pose proof(f_equal snd Eq:globals t=globals u)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&MsgLow&MsgHigh&Top&_).
assert(Fr:table_heap_frame u t hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(Yhr u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|exact(Heap u t hp(conj Group Cat)Fr W)]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(Ready:=fun u:state 64 HostMemory.HostMemory=>commit_rows u tx fence).
assert(RowsExit:forall s t,Yj t=Yj s ->Ready s ->Ready t).
{ intros u t E H;change(Ready(Yj t));now rewrite E. }
assert(RowsMove:forall s t,Good s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ready s ->Ready t).
{ intros u t((G&_) &_)E Dom Byte Q.
pose proof G as(h&os&fs&ws0&Ptr&Align&High&_&_&MsgLow&MsgHigh&Top&_).
pose proof(f_equal fst E:memory t=memory u)as Mem;pose proof(f_equal snd E:globals t=globals u)as Gl.
refine(YQn u t bs tx msg fence first owns h h G Prefix _ Q).
constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
assert(RowsCall:Ready call).
{ change(Ready site);apply(RouteRows site Path).
pose proof(evaluate_clock _ _ _ _ ECall)as CTime;change(clock mid<=clock site-1)in CTime;lia. }
pose proof(YQn call after bs tx msg fence first owns cap cap(proj1(proj1 Pre))Prefix OpenFrame RowsCall)as RowsAfter.
set(watch:=Yiut msg fence).
pose proof(proj1 Init)as(_&_&_&_&_&_&_&Bt&Tf&Fm&Mf&_).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet).
{ intros a A;pose proof(Yiuv after msg fence owns a Fields A);lia. }
assert(Inside:forall a,watch a ->YC fence(w2n first-w2n fence)a).
{ intros a A;pose proof(Yiuv after msg fence owns a Fields A);unfold YC;lia. }
pose proof Cur as(rootRec&RootCur&RootLow&_).
pose proof Layout as(RootRecord&_&sameRec&RootKey&RootGap).
rewrite RootCur in RootKey;injection RootKey as<-.
pose proof(Yhpb input ctxt s0 k after frame rootRec D Root Layout RootCur)as Logs0.
set(Above:=Yiuz frame rootRec).
set(Kept:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a \/Above a ->memory u a=memory after a).
assert(Stack0:Yg8 after frame).
{ destruct(YdfO input ctxt s0 k lower after D U' P' (reached_trans _ _ _ _ _ _ Root(Yrl after))ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(other&rec0&_&_&_&Named0&_&_&Stack0).
unfold YF in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as<-;exact Stack0. }
assert(AboveStack:forall a,Yetj frame a ->Above a).
{ intros a A;destruct(Yetk frame rootRec a RootRecord RootGap A)as((Away&_) &Lower).
split;[lia|intros i K;apply Away;cbn[List.In]in K|- *;tauto]. }
pose proof Geo as(BL&LB&OB&AX&_).
assert(LX:w2n log+YP<=w2n tx)by lia.
set(Bag:=fun(x:state 64 HostMemory.HostMemory)world kb=>Yjn x bs pl rows n bo arr tx log buf msg fence first world kb(fun _ _=>False)).
set(Carry:=fun x=>forall world kb,Bag after world kb ->Bag x world kb).
assert(CarryMove:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Carry x ->Carry y).
{ intros x y Same Dm By Ix w b Old.
apply(YAv x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX);[|exact(Ix w b Old)].
exact(conj(f_equal snd Same)(conj Dm(conj By(fun a _=>f_equal(fun d=>fst d a)Same)))). }
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->Carry post ->YF post frame ->Good post ->Kept post ->Ready post ->Yg8 post frame ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rootRec) ->Good last).
{ intros post To Ev Transport Active(Reg&W)Preserve RowsPost StackPost PostCur.
destruct(YfnG input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ D U' P' (reached_trans _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&started&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as ToLaunch.
assert(L:Yaw en)by exact(Ycc launch en In(Heap post launch h Reg HF W)).
assert(Time:lower<=clock started).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ ToLaunch Entry))as A.
rewrite Run,InitRun in A;cbn[snd]in A;lia. }
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ ToLaunch Entry))as MStart.
pose proof(reached_trans _ _ _ _ _ _ ToLaunch Head)as HeadSite.
assert(StackEn:Ya7 en frame rootRec).
{ split;[exact(proj1 Geometry)|split].
- rewrite(f_equal(@globals _ _)In:globals en=globals launch),(proj1 Cells);exact PostCur.
- split;[exact(proj1(proj2(proj2 Geometry)))|].
change(Yg8(Yj en)frame);rewrite In.
exact(Yf9V post launch frame rootRec RootRecord RootGap StackPost(proj1 Cells) (proj2 Cells rootRec PostCur)). }
assert(KeptEn:forall a,watch a ->memory en a=memory after a).
{ intros a A;exact(eq_trans(Older _ _ a Slab(Inside a A))(Preserve a(or_introl A))). }
assert(FieldsEn:YiMQ en msg fence owns).
{ apply(YiMR after en msg fence owns Fields).
intros a A;exact(KeptEn a(or_introl A)). }
assert(HighEn:forall a,Above a ->memory en a=memory after a).
{ intros a A;exact(eq_trans(f_equal(fun z=>memory z a)In) (eq_trans(Yiv1 post launch frame rootRec RootRecord RootGap PostCur Cells a A) (Preserve a(or_intror A)))). }
destruct(Yiv0 after en frame rootRec msg RootRecord RootGap Logs0 Link HighEn)as(LogsEn&LinkEn).
assert(HeightEn:Yl en frame 16=Word(n2w 0)).
{ refine(eq_trans(HighEn _(AboveStack _(ex_intro _ 16(conj _ eq_refl))))_).
- cbn;auto.
- exact(Yhor input ctxt s0 k after frame D(reached_trans _ _ _ _ _ _ Root(Yrl after)) (proj1(proj2 Layout))). }
pose proof(reached_trans _ _ _ _ _ _ ToLaunch Entry)as Start.
assert(StartupOrigin:wrapper_packet_origin start lower(Yh guestFn_frame_start)en msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&C&N&Hp&Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Start))))))). }
assert(StartupJournal:forall x,reached(Yh guestFn_frame_start)en(Yh guestFn_move_ether)x ->YbF x log).
{ intros x Seen;refine(YmB creation_body entry _ x log(proj1 Me0)ltac:(split;reflexivity)_ Journal).
exact(reached_trans _ _ _ _ _ _ InsideTail(reached_trans _ _ _ _ _ _ Start Seen)). }
assert(Inputs:YiMQ en msg fence owns/\commit_rows en tx fence/\Yl en frame 112=Word msg/\ (exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w/\w2n ptr+104<=w2n frame/\Yhw en frame(ptr+n2w 103)%w)).
{ split.
*exact FieldsEn.
*split;[exact(RowsExit launch en In(YQn post launch bs tx msg fence first owns h h(proj1 Reg)Prefix HF RowsPost))|].
split;[exact LinkEn|exists rootRec;split].
-- rewrite(f_equal(@globals _ _)In:globals en=globals launch),(proj1 Cells);exact PostCur.
-- split;[rewrite Yo by(pose proof(w2n_lt frame);lia);lia|exact(conj RootGap LogsEn)]. }
pose proof Inputs as(Flds&RowsEn&MsgEn&Logs).
assert(Gplaced:Good started/\Ycr head/\ (forall a,watch a \/Yiuu frame a ->memory started a=memory en a)).
{ destruct(Yiuy input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en frame started rv D U P Nib Sponge Bl Arr Floor StartupOrigin(reached_trans _ _ _ _ _ _ Root Start)Room Sub Flds Geometry MsgEn Geo StartupJournal Logs RowsEn InitRun Time RegEn L)as(Rs&Ls&Held).
split;[exact(conj Rs Ls)|split;[|exact Held]].
exact(Yfa2 start en started head lower frame rootRec rv M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root HeadSite) (N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive))Fh MStart StackEn RootRecord RootLow RootGap InitRun(fun a K=>Held a(or_intror(or_introl(or_introl K))))). }
apply(Exit finish last Fend).
pose proof(Ygz last finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Fend)Final)as Rf.
destruct Gplaced as(Gstarted&StackHead&Retained).
assert(HighFields:forall a,YfZv frame a ->memory started a=memory en a)by exact(fun a K=>Retained a(or_intror(or_introl K))).
assert(TargetEq:Yl started msg 32=Yl en msg 32).
{ apply Retained;left;left;right;right;now left. }
assert(Unique:forall ev,YF head ev ->ev=frame).
{ intros ev Key;assert(A:YF head frame).
{ change(YF(Yj head)frame);rewrite Fh;exact(Yfa0 en started frame rv MStart(proj1 Geometry)InitRun). }
unfold YF in A,Key;rewrite A in Key;now injection Key. }
assert(EmptyHead:forall ev,YF head ev ->Ybn head ev 16=0).
{ intros ev Key;rewrite(Unique ev Key);unfold Ybn.
assert(Z:Yl head frame 16=Word(n2w 0)).
{ change(Yl(Yj head)frame 16=Word(n2w 0));rewrite Fh.
refine(eq_trans(HighFields _(or_introl(ex_intro _ 16(conj _ eq_refl))))HeightEn);cbn;auto. }
rewrite Z;reflexivity. }
assert(OwnedHead:YnF owns head).
{ intros ev Key;rewrite(Unique ev Key).
destruct FieldsEn as(_&_& (dst&Name&Query) &_).
exists msg,dst;split.
- pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_&_&MsgLow&MsgHigh&Top&_).
change(w2n hp<=scratchStart)in High;lia.
- split.
+change(Yl(Yj head)frame 112=Word msg);rewrite Fh;exact(eq_trans(HighFields _(or_intror eq_refl))LinkEn).
+split;[change(Yl(Yj head)msg 32=Word dst);rewrite Fh;exact(eq_trans TargetEq Name)|exact Query]. }
pose proof(Exit started head Fh Gstarted)as Gh.
refine(YiMb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns head finish out lower(path_mapped _ _ _ _ Ma HeadSite)Owned Room(conj Gh StackHead)_ Drive T).
intros More Different.
assert(RootQuery:YjB head msg owns).
{ intros key Cell.
destruct FieldsEn as(_&_& (dst&Name&Query) &_).
change(Yl(Yj head)msg 32=Word key)in Cell.
rewrite Fh in Cell;change(Yl started msg 32=Word key)in Cell.
rewrite TargetEq,Name in Cell;injection Cell as<-;exact Query. }
assert(RootLocation:Yyl head msg).
{ apply(YI9 en head msg).
- change(Yl(Yj head)msg 32=Yl en msg 32);rewrite Fh;exact TargetEq.
- exact(proj1(proj2(proj2(proj2 FieldsEn)))). }
assert(InitialTargets:Yoe(Yc9 head) ->Ypv head bs msg(Yc9 head)).
{ intro InitialRoot.
assert(Ptr:forall ev,YF head ev ->Yl head ev 112=Word msg).
{ intros ev A;rewrite(Unique ev A).
change(Yl(Yj head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(HighFields _(or_intror eq_refl))LinkEn). }
assert(K:exists key,Yl head msg 32=Word key).
{ destruct FieldsEn as(_&_& (dst&Name&_) &_).
exists dst;change(Yl(Yj head)msg 32=Word dst);rewrite Fh;exact(eq_trans TargetEq Name). }
destruct K as(dst&Name).
intros ev rec tail(HeadActive&HeadCur&HeadChain).
exact(YiHA head bs msg InitialRoot Ptr(ex_intro _ dst(conj Name(RootLocation dst Name)))ev rec tail(conj HeadActive(conj HeadCur(YhF(Yc9 head)head ev rec _ eq_refl HeadChain)))). }
assert(LaunchLinks:forall child,YF head child ->Ybh head child msg).
{ intros child A;rewrite(Unique child A).
refine(Yiv2 after head frame rootRec msg fence RootRecord RootGap _ _ _).
- exact(Yiv3 input ctxt s0 k lower after frame msg D U' P' Root(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run))Child Named(proj1(proj1(proj1 Fields))) (YfnI after bs tx msg fence first owns(proj1 Init))).
- intros a K;change(memory(Yj head)a=memory after a);rewrite Fh.
exact(eq_trans(Retained a(or_introl K))(KeptEn a K)).
- intros a K B;change(memory(Yj head)a=memory after a);rewrite Fh.
exact(eq_trans(Retained a(or_intror K))(HighEn a B)). }
assert(LoopJournal:forall x,reached driver head Qa4.Yb8 x ->YbF x log).
{ intros x Seen;refine(YmB creation_body entry _ x log(proj1 Me0)ltac:(split;reflexivity)_ Journal).
exact(reached_trans _ _ _ _ _ _ InsideTail(reached_trans _ _ _ _ _ _ HeadSite Seen)). }
pose proof(DriveLinks head out finish HeadSite Drive T Gh Rf StackHead More Different)as Sites.
assert(EntryStorage:lower+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first).
{ intro TimeHead.
destruct StartBag as(world&kb&Prev&EntryBag).
assert(SiteTime:lower<=clock site).
{ pose proof(evaluate_clock _ _ _ _ ECall)as CTime;change(clock mid<=clock site-1)in CTime;lia. }
pose proof(YiQc site call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl(ToSite site world kb Prev Path SiteTime EntryBag))as InputBag.
pose proof OpenFrame as[Pin Pout AlignOpen SpanOpen _ _ DomainOpen ByteOpen OlderOpen].
pose proof(YiS2 call after cap cap bs pl rows n bo arr tx log buf msg fence first world kb Prev Pin Pout AlignOpen SpanOpen DomainOpen ByteOpen OpenGlobals BL LX(fun a _=>OlderOpen a)InputBag)as Seed0.
set(X:=fun(_:word 64) (_:N)=>False).
pose proof(Transport world kb(YjKS after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed0))as Bundle.
pose proof Geo as(Before&LT&BA&AT&_).
assert(After:w2n log+YP<=w2n tx)by lia.
pose proof(YiS7 post launch en h bs pl rows n bo arr tx log buf msg fence first world kb X Before After HF Cells In Bundle)as Opened.
pose proof(YjKT input ctxt s0 k en started rv bs pl rows n bo arr tx log buf msg fence first world kb X D(reached_trans _ _ _ _ _ _ Root Start)InitRun Opened)as Work.
pose proof(YmB creation_body entry _ en log(proj1 Me0)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ InsideTail Start)Journal)as Names.
destruct(YjKX input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en frame started rv world kb(fun _ _=>False)D U P Nib Sponge Bl Arr Floor StartupOrigin(reached_trans _ _ _ _ _ _ Root Start)Room Sub Flds Geometry MsgEn Geo StartupJournal Logs RowsEn InitRun Time RegEn L ltac:(lia) (proj1 Names)Work(fun _ _ E=>False_rect _ E) (YjKS en bs pl rows n bo arr tx log buf msg fence first world kb X Opened))as(_&_&Stored&_).
right;right;left;exists world,kb,(fun _ _=>False).
exact(YiQc started head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Fh Stored). }
exact(YiMu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns entry head lower seen(path_mapped _ _ _ _ Ma HeadSite)Owned Room(reached_trans _ _ _ _ _ _ InsideTail HeadSite)SaveRestore LiveRestore Publish(YiMy input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YaA after head D U P Digit Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root HeadSite Room Sub KeyEnd Geo EmptyHead OwnedHead(YiXW bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k head lower D U P SeedHeads(proj1 M) (reached_trans _ _ _ _ _ _ Root HeadSite)Digit Sponge Bl Floor Arr(fun x len X=>Sub x len(or_introl X))KeyEnd Geo LoopJournal(proj1(proj1 Gh))RootQuery InitialTargets LaunchLinks EmptyHead(path_mapped _ _ _ _ Ma HeadSite)Owned Room OwnedHead(fun a b op Here=>YQV input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YaA after a b op D U P Digit Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root(reached_trans _ _ _ _ _ _ HeadSite Here)Room Sub KeyEnd Geo)EntryStorage Sites))). }
pose proof(proj1(proj2 Layout))as Active.
destruct(YfnP after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+exact(CarryMove after post Same(YbJ _ _ _ _ At)(Qbj.reached_byte_order _ _ _ _ At)(fun _ _ h=>h)).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(Move after post Ma Same(YbJ _ _ _ _ At)(Qbj.reached_byte_order _ _ _ _ At)Initial).
+intros a _;now rewrite(f_equal fst Same:memory post=memory after).
+exact(RowsMove after post Initial Same(YbJ _ _ _ _ At)(Qbj.reached_byte_order _ _ _ _ At)RowsAfter).
+exact(Yd91 after post frame Same Stack0).
+rewrite(f_equal snd Same:globals post=globals after);exact RootCur.
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as RootDepth.
assert(Order:Yeq(w2n rootRec)(globals depth)).
{ destruct(YGi start depth(proj1 M)RootDepth)as(_&current&NameCur&Bound).
rewrite(f_equal snd Eq:globals depth=globals after),RootCur in NameCur;injection NameCur as<-;exact Bound. }
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
pose proof(YaP _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
set(Tracked:=fun u=>Good u/\Ready u/\Kept u).
assert(KeepExit:forall s t,Yj t=Yj s ->Tracked s ->Tracked t).
{ intros u t E(G&Q&H);split;[exact(Exit u t E G)|split;[exact(RowsExit u t E Q)|intros a A;rewrite(f_equal(@memory _ _)E:memory t=memory u);exact(H a A)]]. }
set(Both:=fun x=>Tracked x/\Carry x).
assert(BothExit:forall s t,Yj t=Yj s ->Both s ->Both t).
{ intros a b FrameB(Tr&I);split;[exact(KeepExit a b FrameB Tr)|].
intros w j Old;exact(YiQc a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX FrameB(I w j Old)). }
assert(Gboth:Both finish).
{ destruct Fields as(((_&_&Env&Empty) &_) &Zero& (key&Addr&Query) &PlaceKey&Sender).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
destruct(YRz raised depth finish frame msg fence v(proj1 Md)ltac:(unfold YF;now rewrite Gl) (Ycn depth frame 112 Md Rec ltac:(lia)eq_refl)ltac:(unfold Yl;now rewrite Mem)ltac:(unfold Yl;now rewrite Mem)ltac:(unfold Yl;now rewrite Mem)Body)as(dispatch&ended&rv&ToBody&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(BothExit ended finish End).
refine(YivG Both frame(fun u t _=>BothExit u t)_ raised dispatch ended msg key rv Ms _ _ _ _ Eval(BothExit depth dispatch Frame(conj(conj Gd(conj(RowsMove after depth Initial Eq Dom Byte RowsAfter)_)) (CarryMove after depth Eq Dom Byte(fun _ _ h=>h))))_).
- intros flag fa fb result MapA(Tr&CarryA)Live RunA;split.
2:{ intros w j Old;exact(YivF flag fa fb frame result bs pl rows n bo arr tx log buf msg fence first w j _ Rec MapA Live RunA BL LX(CarryA w j Old)). }
refine(YhpY Tracked frame Rec _ _ _ flag fa fb result MapA(conj Tr Live)RunA).
*intros u t Mu E Dom' Byte' (G&Q&H);split;[exact(Move u t Mu E Dom' Byte' G)|].
split;[exact(RowsMove u t G E Dom' Byte' Q)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(H a A).
*intros u(((G&_) &_) &_);destruct G as(h&os&fs&ws0&Ptr&Al&Max&_);exists h;auto.
*intros u t h Mu Fr A I Cell((R&W) &Q&H);split.
-- split;[exact(Yhr u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mu R Owned Room Fr A I)|exact(Heap u t h R Fr W)].
-- split;[exact(YQn u t bs tx msg fence first owns h h(proj1 R)Prefix Fr Q)|].
intros a[B|B].
2:{ exact(eq_trans(Cell a(proj2 B))(H a(or_intror B))). }
rewrite(table_older_words _ _ _ _ Fr);[exact(H a(or_introl B))|].
pose proof(proj1 R)as(h1&os&fs&ws0' &Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as<-.
pose proof(Fits _ _ Owned);pose proof(Range a B);lia.
- unfold YF;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Active.
- split;[exact(Ycn dispatch frame 112 Ms Rec ltac:(lia)eq_refl)|].
unfold Yl;rewrite(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;exact Link.
- unfold Yl;rewrite(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;exact Zero.
- unfold Yl;rewrite(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;exact Addr.
- intros a _;now rewrite Mem.
- intros x fin value Earlier Name Read(((R&W) &Q&H) &CarryX).
pose proof(reached_trans _ _ _ _ _ _ Depth(reached_trans _ _ _ _ _ _ ToBody Earlier))as Nested.
pose proof(reached_trans _ _ _ _ _ _ Root Nested)as ToRead.
assert(O:wrapper_packet_origin start lower(Yh guestFn_get_pre_state_account)x msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&C&N&Hp&Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(YaP _ _ _ _ Nested)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
pose proof(registered_account_read_updates _(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia)Room Range Sub(fun a A=>ex_intro _ fence(ex_intro _ _(conj Slab(Inside a A))))Name Query)as Updates.
destruct(YiMJ _(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)ToRead Read ltac:(lia)Room Sub(fun a A=>proj2(Range a A))Updates(YiML _(or_intror(or_intror eq_refl))x lower bs tx msg fence first owns key(path_mapped _ _ _ _ M ToRead)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R W)as(Wf&Rf&Kf).
split.
2:{ intros world kb Old.
destruct(PlaceKey key Addr)as(Al&Low).
exact(YjKY input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first world kb key packet D O U P Read ltac:(lia)BL LX ltac:(lia)ltac:(lia)W(Y6a x bs tx msg fence first owns key(proj1 R)Al Low Query)Name(Yex fin bs tx msg fence first _ owns(proj1 Rf) (fun _ _ E=>False_rect _ E)) (CarryX world kb Old)). }
split;[exact(conj Rf Wf)|].
split;[|].
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value(or_intror(or_intror eq_refl))ProofBatch0118.QcGs.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia)Room(fun a A=>proj2(Range a A))Sub(ex_intro _ key(conj Name Query))Updates R Q)). }
intros a[A|A];[exact(eq_trans(Kf a A)(H a(or_introl A)))|].
pose proof(proj1 A)as HighCell.
exact(eq_trans(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key a(w2n rootRec)D U P Nib Sponge Bl Arr Floor O RootDepth(reached_trans _ _ _ _ _ _ ToBody Earlier)Order ltac:(lia)ltac:(lia)Read ltac:(lia)Room Sub Name Query R) (H a(or_intror A))). }
destruct Gboth as((Gf&RowsF&KeptF) &CarryF).
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
pose proof(YaP _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(Live:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Done:registered done)by exact(Ygz last done _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym End)Final).
apply(Exit done last End).
destruct(classic(YBm handler))as[Match|No].
{ split;[exact Done|].
refine(Yihb start handler done lower frame msg _ bs tx fence first owns M(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Entry)_(proj1 Layout)Live N Match Handler Slab(proj1 RegH)WordsH).
pose proof(evaluate_clock _ _ _ _ Handler);lia. }
assert(Auth:~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:Yd9 frame)by(apply Ylv;rewrite<-(proj2 Md);apply(Ycn depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd85 depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact(proj1(proj2 Layout))|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(proj2(proj2(proj1(proj1 Fields)))).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(CarryMove finish post Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact CarryF].
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact Gf].
*intros a A;rewrite(f_equal fst Same:memory post=memory finish);exact(KeptF a A).
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(RowsMove finish post Gf Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact RowsF].
*apply(Yd91 finish post frame Same).
apply(Yf9W depth finish frame false v(proj1 Md) (Yd91 after depth frame Eq Stack0)Body).
intros a A;rewrite(KeptF a(or_intror(AboveStack a A)));now rewrite(f_equal fst Eq:memory depth=memory after).
*rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbN _ _(@YnJ _ _)_(proj2 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact RootCur.
Qed.
End QcsM.
Module QcsN.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQE Qbw QgL QbfY Qas QZ QT QU QD4 Qdv QPT QcGj Qb3b QlD Qan Qah QaE QaM QQ QcU QdV Qbv Qac Qai QbR9 Qkm QJ QcTW QcTi Qmq QT1 QcPf Qagk Qfp Qs4 QDh Qj5 QY QN Qdf QG Qay Qco QU4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yuw(strlit "increment_nonce")[Var Local(strlit "target")])Yfp).
Theorem YjKb input ctxt initial k lower(entry s:S)msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YDn entry bs tx log msg fence first owns ->Yaw entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(YoX(strlit "process_message"))Yfp s creation_body entry ->lower<=clock s ->Yjn entry bs pl rows n bo arr tx log buf msg fence first world kb X ->Yjn s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P(site&l&v&Seen&Bound&_&_&_&_&Later)Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybe(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(YdUV start _(proj1 Map)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Wrapper)Later)as M.
destruct(Yhnz entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(QlD.YwC creation_body entry _ Yfp s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(QlD.YwC creation_body entry _ Yfp s _ Yfp marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3b.YUv _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(Yhnk entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yl entry msg 32=Word key)by(unfold Yl in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y6a z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:Yjn z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(YAv entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybu z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YIp entry z Data Dom Byte Links)as W.
pose proof(YvB z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y6i z marked _ _ Execute)as(pc&ls&sh&rv&fin& (args&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yeb _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(YoH z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiS3 en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(YiQc z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YUF en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yci en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(Y6i m s _ _ Inc)as(b&ll&rt&value&last&Enter&Call&_& ->).
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yeb _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yh guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(YoH fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(YmB creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
apply(YiQc last(set_locals(locals m)last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(YiS4 X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value D Init(reached_trans _ _ _ _ _ _ Route V)U P Mm Tu Arg(or_intror Ku)J Sponge Call Cut(YiQc fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
End QcsN.
Module QYS.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QZ QT QU Qaw QbU Qkx Qah QbJ QQ QaH Qac Qai Qd6 QJ QaV QcS6 Q3D QDh Qj5 QY QaQ QN QcHV QG Qco QBa QaC Qkf Qca7 QcH2 QPT Qas Qcl2 Qcl3 Qd3 Qan Qdv QMD Qcde QcsG QclA QcsM Qay Q3J QUj Qgu QhP QcO QcsN Qya QVN.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YjKc msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,let child:=Yh guestFn_process_create_message in let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in Ya en(strlit "msg")msg ->YDn en bs tx log msg fence first owns ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->registered mid ->Yaw en ->forall target sender(extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in Yl en msg 32=Word target ->Yl en msg 16=Word sender ->Y7 en bs tx msg fence first protected ->Yca 20 protected target ->Yca 20 protected sender ->YjKQ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected/\ YjKZ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected start.
End Creation.
Theorem YjKd input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->YiMN start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjKc start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjKO start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch(fun st packet stop=>YDn st bs tx log msg fence first(Yaj base packet stop)).
Proof.
intros D start U P SeedHeads Digit Nib Sponge Bl Arr Floor KeyEnd Bounds Included Watched Sources en mid val packet stop child owns registered Named Seed0(other&Other&Al&Hold)Origin Root Run Time Room Fit Before Init Final Links Bag.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
specialize(Sources en mid val packet stop Named Seed0 Origin Root Run Time Room Fit Before Init Final Links).
specialize(Watched en mid val packet stop Named Seed0 Origin Root Run Time Room Fit Before Init).
pose proof Seed0 as(Seed&Names&Env&Zero&Loc&SenderSeed).
destruct(proj2 Seed)as(target&previous&TargetCell&Gr0&Q0).
destruct(Yhpe en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)as(YLP&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
rewrite SenderCell in Other;injection Other as<-.
set(protected:=fun b len=>owns b len \/YLP b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YSF msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
specialize(Watched target sender YLP TargetCell SenderCell TargetTables TargetQuery SenderQuery).
specialize(Sources target sender YLP TargetCell SenderCell TargetTables TargetQuery SenderQuery).
destruct Watched as(Watched&RouteRows).
assert(Protect:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
assert(BroadKey:Yhng en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yd3 en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(Mark:YiMU en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected).
{ intros s t Ms Data Dom Byte Target Eval(R&W).
destruct(Yhof en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
exact(conj Rt(YigN en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Ms R BroadKey Data Dom Byte Target Eval W)). }
assert(Nonce:YiMV en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected).
{ intros s t At Key(R&W)Eval Cut.
exact(Yiui en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected s t(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)At Cut Key R(Protect _ _(or_intror(conj eq_refl eq_refl)))Room W(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop protected D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room)Eval). }
destruct Sources as(Live&BodySites).
assert(Install:YGf en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected child).
{ exact(YII input ctxt s0 k lower child en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Nib Sponge Bl Arr Floor Protect KeyEnd Bounds Names ltac:(split;reflexivity) (wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Room). }
assert(Restore:YiMW en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected).
{ intros q args s undoBody ls rt r z At Here Enter call Ev Flow Cut(R&W).
exact(YjKR en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected(path_mapped _ _ _ _ M Root)Bounds Live q args s undoBody ls rt r z At Here Enter Ev Flow Cut R W). }
pose proof Bounds as(BL&LB&BA&AT&_).
pose proof(Yiuq input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room(YjKa input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen D U P SeedHeads(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(apply Protect;left;right;auto)Room Digit Nib Sponge Bl Floor Arr Protect RouteRows KeyEnd Bounds Names(path_mapped _ _ _ _ M Root) (proj2(proj1(proj2(proj2(proj2 Watched)))))Restore Install(fun u world kb X=>YjKb input ctxt s0 k lower en u msg packet bs pl rows n bo arr tx log buf fence first owns world kb X D U P Origin Named Seed0 Links BL ltac:(lia)ltac:(lia)ltac:(lia))Bag BodySites))as Process.
refine(proj2(YiMZ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen mid val(path_mapped _ _ _ _ M Root)Run Time(or_introl(or_intror(conj eq_refl eq_refl)))Room _ _ Named(proj1(proj1 Seed)) (conj Env(conj Zero(conj(ex_intro _ target(conj TargetCell TargetQuery))(conj Loc(ex_intro _ sender(conj SenderCell(conj SenderQuery(conj Al(or_introl(or_introl Hold))))))))))_ Watched Mark Nonce Restore Process _(conj(conj TargetTables(proj2 Init))Links))).
unfold child in Root,Run.
+exact(QbJ.YeV input ctxt s0 k QG.entry_call _ en _ D Root(or_introl eq_refl)).
+intros s t fr Visit Exec;unfold child in Run;pose proof(YaP _ _ _ _ Visit)as T;change(clock(snd(evaluate(Yh guestFn_process_create_message,en)))<=clock(snd(evaluate(QaH.Yco,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(QBa.YcSt start s t _ fr lower M(Qaw.Yac _ _ _ D)_ _(or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Visit)Exec ltac:(lia)).
*intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia)Arena).
*intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia)S A).
+intros a[Field|[->|[->| ->]]];unfold seen;auto 8.
+intros call fin ptr len value At OriginKey Code Len Small Range Exec Cut Pre.
destruct(YikT en call msg ptr seen protected(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))OriginKey)as(dst&Address&Query).
refine(Install call fin ptr len value At _ Code Len Small Range Exec Cut Pre).
exists dst,protected;exact(conj Address(conj(proj1(proj1 Pre))Query)).
Qed.
End QYS.
Module QSr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qai Qab QQ QG QN QT Qac Qag Qby Qay Qln QuD QfQ Qdl Qxa Qez QeD Qkx.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz QkD.
Import Qa8 Qau QaT Qbh Qbl Q2B QBs Q3i Qhj.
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
Import Qah QeL QnM QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import Qcb QZ Qag QbY Qak Qac Qc7 Qgn QaM Qab QXc.
Import QaL QaP.
Import QY1 QkD ProtectedGlobal Qbv Qcc.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qat Qau QeJ QBs QDo Q3h.
Import QaC Qas QHR QaE Qkf QaK Qa0 QbM Qbs Q2h QTy QnN QaQ Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa9 Qa7 Qdv QbU Q3Q QcB Qj5 Qco QfJ Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b QEm QVJ Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Q5H Qp9 Qd8.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YjKe(s:S)bs tx msg r:=exists hp old fresh warm,Yn s hp/\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\ List.Forall2(YaV s tx)tx_rows fresh/\ List.Forall2(YaV s msg)message_access_rows warm/\ (forall q,List.In q((old++fresh)++warm) ->Ybi s hp q) /\List.In r((old++fresh)++warm).
Definition YjKf(s:S)bo arr(V owns:word 64->N->Prop)b len:=owns b len \/exists hp,Yn s hp/\YjJt s hp bo arr V b len.
  Definition YjKg(s:S)bs bo arr c V tx msg:=forall hp,Yn s hp ->YEb s hp bs bo arr c V/\YRn s hp arr V/\ forall b len,YjJt s hp bo arr V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\ forall r,YjKe s bs tx msg r ->forall q k,YV r q k ->YU b len q k.
Lemma YjKh(s:S)bs bo arr c V tx msg fence first owns:YjKg s bs bo arr c V tx msg ->Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first(YjKf s bo arr V owns).
Proof.
intros Res(hp&old&fresh&warm&H&A&Max&X1&X2&X3&X4&X5&B&T&O&R&W& (Items&Pairs) &Unique&Bounds).
destruct(Res hp H)as(_&_&Fresh).
exists hp,old,fresh,warm;do 13(split;[assumption|]);split;[split;[|exact Pairs]|split;[exact Unique|]].
- intros r In;destruct(Items r In)as(Ready&Apart);split;[exact Ready|].
intros b k q l[Old|(h&Hh&Reg)]Seg;[exact(Apart b k q l Old Seg)|].
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
apply(proj2(proj2(proj2(Fresh b k Reg)))r);[exists hp,old,fresh,warm;do 4(split;[assumption|]);split;[intros x X;exact(proj1(Items x X))|exact In]|exact Seg].
- intros b k[Old|(h&Hh&Reg)];[exact(Bounds b k Old)|].
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
destruct(Fresh b k Reg)as(F1&F2&F3&_);auto.
Qed.
  Definition Y5Y pl bo raw stable(held:word 64->word_lab 64->Prop)a:=YgA pl bo a \/a=(bo+n2w 32)%w \/a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/header_word raw a \/header_word stable a \/exists v,held a v.
Theorem YjKi(start site ret:S)lower ls msg ptr packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor fence first owns held:let V:=Yh6 raw rdata rcap stable sdata scap in let s:=set_locals ls(dec_clock site)in let watch:=Y5Y pl bo raw stable held in mapped start ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->YenG bo arr pl rows n bs c s msg ptr tx log buf dir floor fence first ->Yn s packet -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns bo(Ydl bo arr) ->YaW s bs tx msg fence first owns -> (forall a,watch a ->w2n a+8<=w2n packet) -> (sourceBase<=w2n ptr ->YenH start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) -> (sourceBase<=w2n ptr ->Yihf start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) ->Yihg start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch ->Yaw site ->Ylu bo arr pl rows n bs(fun x=>x=c)site ->YbF site log ->FLOOKUP(globals site)(strlit "bal_key_buf")=Some(ValWord buf) ->Yao site bo 40 raw ->Yao site bo 72 stable ->Yl site bo 32=Word rcs ->YHK site raw rdata rn rcap packet ->YHK site stable sdata sn scap packet ->YU raw 24 stable 24 ->YU rdata(8*rcap)stable 24 -> (forall p v,held p v ->memory site p=v) ->YdS start ret bs arr -> (forall stop,Y7 ret bs tx msg fence first(Yaj owns packet stop) ->Ym6 ret bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet) ->YbT ret bo arr pl rows n bs c ->YjKg ret bs bo arr c V tx msg) ->exists stop,settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop(YjKf ret bo arr V(Yaj owns packet stop))held ret.
Proof.
intros V s watch M At Enter Run Cut Layout Hp Cover OwnRec Tables Room Process PLinks CLinks Links Inv Names BufG RawSlot StSlot Rcs RawFit StFit Sep1 Sep2 Held Cache Resv.
pose proof Layout as(Msg&MsgIn&Ptr&Kind&Geo&Sk&J&_&Before).
destruct(Yihh start lower bo arr pl rows n bs c site ls ret msg ptr packet tx log buf dir floor fence first owns watch M At Enter Run Cut Msg MsgIn Ptr Kind Hp Cover Tables Before Room Process PLinks CLinks(Ycc site s eq_refl Links))as(LinksT&stop&Own&Reg&Keep).
assert(Child:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Child)as Ms.
assert(Mem:forall a,watch a ->memory ret a=memory site a)by(intros a W;exact(Keep a W(Room a W))).
destruct(YenD s ret packet bs pl rows n bo arr tx log buf c dir floor msg fence first stop owns Ms Run(YeYQ bo arr pl rows n bs(fun x=>x=c)site s(path_mapped _ _ _ _ M At)eq_refl Inv)Geo Sk J Cover OwnRec Own Reg(fun a E=>Mem a(or_introl E)))as((_&Cat) &Rows).
exists stop.
specialize(Resv stop Own Reg(Cat c eq_refl)).
pose proof Own as(top&_&_&_&Top&_&Lim&_).
destruct(Resv top Top)as(RegC&Clear&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(Grow:w2n packet<=w2n top).
{ pose proof Own as(h&_&_&_&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bd).
unfold Yn in Top,Hh;rewrite Top in Hh;injection Hh as<-.
destruct(Bd packet _(or_intror(conj eq_refl eq_refl)))as(_&_&E);lia. }
assert(Fits:forall l d k cp,(l=raw \/l=stable) ->YHK site l d k cp packet ->YHK ret l d k cp top).
{ intros l d k cp Which F;refine(YjJ3 site ret l d k cp packet top _(conj Grow Lim)F).
intros a W;apply Mem;unfold watch,Y5Y;destruct Which as[-> | ->];tauto. }
split;[|split;[|split;[exact LinksT|split;[|split;[|split;[|split]]]]]].
- split;[exact Cache|exists top;split;[exact Lim|split;[|split;[exact Rows|]]]].
+split;[exact Top|split;[exact(Cat c eq_refl)|]].
split;[destruct RawSlot as(D1&E1);split;[rewrite Dom;exact D1|unfold Yl in*;rewrite Mem;[exact E1|unfold watch,Y5Y;tauto]]|].
split;[destruct StSlot as(D1&E1);split;[rewrite Dom;exact D1|unfold Yl in*;rewrite Mem;[exact E1|unfold watch,Y5Y;tauto]]|].
split;[exact(Fits _ _ _ _(or_introl eq_refl)RawFit)|split;[exact(Fits _ _ _ _(or_intror eq_refl)StFit)|]].
split;[exact Sep1|split;[exact Sep2|exact(conj RegC Clear)]].
+unfold Yl in*;rewrite Mem;[exact Rcs|unfold watch,Y5Y;tauto].
- split;[exact(YjKh ret bs bo arr c V tx msg fence first _ Resv Own)|exact Reg].
- exists top;split;[exact Top|intros b len R;right;exists top;exact(conj Top R)].
- destruct Names as(N1&N2);split.
+rewrite(Yap _ _(proj2(proj1 journal_globals_fixed))(Ybe,s)(proj1 Ms)eq_refl _ _ Run);exact N1.
+rewrite(Yap _ _(proj2(proj2 journal_globals_fixed))(Ybe,s)(proj1 Ms)eq_refl _ _ Run);exact N2.
- change(FLOOKUP(globals ret)Ybv=Some(ValWord buf));rewrite(Yap _ _(proj1 builder_key_checks)(Ybe,s)(proj1 Ms) (proj2(proj2(proj2 builder_key_checks)))_ _ Run);exact BufG.
- destruct initialized_tail_checked as(_&_&_&_&_&Table&_).
rewrite(Yap _ _ Table(Ybe,s)(proj1 Ms) (eq_refl:keeps_key sk_key Ydx Ybe=true)_ _ Run);exact Sk.
- intros p v H;rewrite Mem;[exact(Held p v H)|unfold watch,Y5Y;right;right;right;right;right;right;exists v;exact H].
Qed.
  Definition YjKj(start:S) (bo arr bs pl tx log buf:word 64) (floor:N) (msg packet:word 64) (owns:word 64->N->Prop) (held:word 64->word_lab 64->Prop):=w2n msg+176<=w2n packet/\YbX bs tx log bo arr floor/\w2n(YD bs)+64<=w2n bo/\ Yal bs tx/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ QrY.Ydk start pl/\w2n pl<=w2n bs/\ forall p v,held p v ->exists b len,owns b len/\YC b len p/\w2n log+YP<=w2n b/\w2n(YD bs)+64<=w2n b.
Lemma YjKk(start:S)bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held(more:word 64->N->Prop): (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YjKj start bo arr bs pl tx log buf floor msg packet owns held -> (forall b len,Yaj owns packet stop b len ->more b len) ->YjJy start bo arr pl rows n bs tx log buf floor msg fence first packet stop more held.
Proof.
intros Base(X1&X2&X3&X4&X5&X6&X7&X8&X9&Held)More.
split;[intros b len[B|B];apply More;[left;exact(Base b len B)|right;exact B]|].
do 9(split;[assumption|]);intros p v H;destruct(Held p v H)as(b&len&O&Rest);exists b,len;split;[apply More;left;exact O|exact Rest].
Qed.
  Definition YjKl(start site ret:S)lower ls packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held:=let V:=Yh6 raw rdata rcap stable sdata scap in let s:=set_locals ls(dec_clock site)in let watch:=Y5Y pl bo raw stable held in YenG bo arr pl rows n bs c s msg ptr tx log buf dir floor fence first/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns bo(Ydl bo arr) /\ YaW s bs tx msg fence first owns/\ (forall a,watch a ->w2n a+8<=w2n packet) /\ ((sourceBase<=w2n ptr ->YenH start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) /\ (sourceBase<=w2n ptr ->Yihf start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) /\ Yihg start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) /\ (Yaw site/\Ylu bo arr pl rows n bs(fun x=>x=c)site/\ YbF site log/\FLOOKUP(globals site)(strlit "bal_key_buf")=Some(ValWord buf)) /\ (Yao site bo 40 raw/\Yao site bo 72 stable/\Yl site bo 32=Word rcs/\ YHK site raw rdata rn rcap packet/\YHK site stable sdata sn scap packet/\ YU raw 24 stable 24/\YU rdata(8*rcap)stable 24/\ forall p v,held p v ->memory site p=v) /\ YjKj start bo arr bs pl tx log buf floor msg packet owns held/\ forall stop,Y7 ret bs tx msg fence first(Yaj owns packet stop) ->Ym6 ret bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet) ->YbT ret bo arr pl rows n bs c ->YjKg ret bs bo arr c V tx msg.
Theorem loop_geometry_from_message input ctxt s0 k lower out0 en caller cut b env sender fee site ls ret packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out0 ->reached Yas out0 Yaf en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yaf en Yd4 caller ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->Yob start b bo arr ->Yl b bo 32=Word rcs -> (forall pub count,reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->reached Yaf en YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->caller=set_var(strlit "out")(ValWord packet)(set_locals(locals site)ret) ->YdS start caller bs arr ->YjKl start site ret lower ls packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->Ya caller(strlit "sender")sender ->credited bs owns sender ->FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->Yiw8 start caller bo arr pl rows n bs/\ QDo.Yiw5 start caller bo arr pl rows n bs.
Proof.
intros D start U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Site Enter Body Tr Eq Cache(Layout&Cover&OwnRec&Tables&Room& (Pr&Pl&Cl) & (Links&Inv&Names&BufG) & (L1&L2&Rcs&F1&F2&S1&S2&Held) &Order&Res)Sender Sd Env Fee Fd.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Under)as Root.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as RootS.
assert(Re:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RootS|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M0 Re)as Me.
pose proof(YI _ _ _ _ Body Me)as Mr.
destruct(Yza _ ret _(proj1 Me)Body)as(o&E&Hp&_);injection E as<-.
assert(CacheR:YdS start ret bs arr).
{ rewrite Eq in Cache;exact Cache. }
destruct(YjKi start site ret lower ls msg ptr packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor fence first owns held M0 RootS Enter Body Tr Layout Hp Cover OwnRec Tables Room Pr Pl Cl Links Inv Names BufG L1 L2 Rcs F1 F2 S1 S2 Held CacheR Res)as(stop&Done).
set(more:=YjKf ret bo arr(Yh6 raw rdata rcap stable sdata scap)(Yaj owns packet stop))in*.
assert(Wide:YjJy start bo arr pl rows n bs tx log buf floor msg fence first packet stop more held)by(apply(YjKk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns _ _ Cover);[exact Order|intros;now left]).
assert(Grow:forall t,credited bs owns t ->credited bs more t)by(intros t[L|(Al&O)];[now left|right;split;[exact Al|left;left;exact O]]).
assert(World:forall w,FLOOKUP(globals ret)(strlit "ws")=Some(ValWord w) ->QrY.Ydk start w).
{ intros w W;refine(YjKH input ctxt s0 k Yd4 caller w D _(reached_trans _ _ _ _ _ _ Root Msg)_);[vm_compute;reflexivity|rewrite Eq;exact W]. }
refine(YjKJ input ctxt s0 k lower out0 en caller cut b env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop more held D U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Wide _ Sender(Grow _ Sd)Env Fee(Grow _ Fd)).
rewrite Eq;refine(YjK4 start ret _ bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop more held Wide Mr _ _ _ _ World Done);intros;reflexivity.
Qed.
End QSr.
Module QZ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 Qq7 QJ Qae Qab QN QT Qln Qx9 QaC QaK.
Open Scope N_scope.
Import Qat.
Import Qiz.
Import Qa8 Qau QaT Qbh QeN Qb2 Q2B QBs Q3i.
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
Import QeL QJ SiteTracker QN QT Qae.
Import QbY Qc7 Qgn QaM Qab QXc.
Import QaP.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qat Qau Qct QBs QDo Q3h QUk QSr QwM Qkx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjKm(s:S)hp tab parts b len:YVl s hp tab 20 24 parts b len ->24<=len.
Proof.
intros(ks&ns&ord&pos&cap&_&_&Cap&_&_& [(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]]);lia.
Qed.
  Definition reads_clear(t:S)bs pl rows n bo arr tx log buf c dir floor msg packet bytes(V:word 64->N->Prop):=YVS t bs pl rows n bo arr tx log buf c dir floor packet bytes(fun hp parts records zones=>(forall b len,V b len ->YcL parts records zones b len) /\ YBY t hp parts records zones msg) /\ (forall hp r,Yn t hp ->FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq r)) ->YaD t hp r ->Yav V r/\ forall warm,List.Forall2(YaV t msg)message_access_rows warm -> (forall q,List.In q warm ->Ybi t hp q) ->forall q,List.In q warm ->Yav(YV r)q) /\ forall hp w item,Yn t hp ->Yb0 t hp w item ->forall b len,YV item b len ->w2n arr+128<=w2n b -> (forall p k,V p k ->YU p k b len) /\ forall r,YjKe t bs tx msg r ->forall q k,YV r q k ->YU b len q k.
  End QZ7.
Module QcsO.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qas QT QcGo QbR9 QcHU QJ Qab QcH0 QDh QcB QcGp Qj5 Qat QaM.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import FunctionalExtensionality PropExtensionality.
Import Q3J QbG QcP QaK Qau Qkx Qjx QcHD QcHC Q7R Q90 Qb3N QbRD Q92 QcGz QcGo QcGn.
  Definition YjKn(bs a:word 64):=88<=w2n a/\w2n a<=w2n bs.
Lemma YjKo bs pl lo rows n log bo arr builder tx r:YjKn bs pl ->YjKn bs lo ->Yav(YdF(YbC bs pl rows n log bo arr builder tx)tx)r ->Yav(YdF(YbC bs lo rows n log bo arr builder tx)tx)r.
Proof.
intros P[L H]A b len c k B C.
destruct B as[[Q|[[-> ->]|Q]]|Q].
- apply A;[left;left;exact Q|exact C].
- specialize(A(n2w 88) (w2n bs+80-88)c k(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))C).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in A;lia.
- apply A;[left;right;right;exact Q|exact C].
- apply A;[right;exact Q|exact C].
Qed.
Definition YjKp {F}(bs pl:word 64)(s:state 64 F):=YVS s bs pl.
Lemma YjKq {F} bs pl lo:YjKn bs pl ->YjKn bs lo -> @YjKp F bs pl= @YjKp F bs lo.
Proof.
intros P L.
repeat(apply functional_extensionality_dep;intro).
unfold YjKp,YVS,Ydd.
cbv zeta.
match goal with|- context[Yav(YdF(YbC bs pl ?rs ?n ?lg ?bo ?arr ?b ?tx) ?tx)] =>assert(E:Yav(YdF(YbC bs pl rs n lg bo arr b tx)tx)=Yav(YdF(YbC bs lo rs n lg bo arr b tx)tx))by(apply functional_extensionality_dep;intro r;apply propositional_extensionality;split;apply YjKo;assumption)end.
rewrite E;reflexivity.
Qed.
Lemma YjKr {F}(start:state 64 F)lower bo arr pl lo rows n bs ws:YjKn bs pl ->YjKn bs lo ->Yhpf start lower bo arr pl rows n bs ws=Yhpf start lower bo arr lo rows n bs ws.
Proof.
intros P L.
unfold Yhpf,Yhoa,YhoY,YhoW,Yhpc,Yhp8,Yhp6,Yhp3,Yhp1,Yhp0,Yg6P,Yetp,YemW,Yg6s,YfBo,YbE,Ym6.
change(@YVS F)with(fun s b p=>@YjKp F b p s).
cbv beta.
rewrite(@YjKq F bs pl lo P L);reflexivity.
Qed.
Lemma YjKs {F}(start:state 64 F)lower bo arr pl lo rows n bs ws:YjKn bs pl ->YjKn bs lo ->YiMN start lower bo arr pl rows n bs ws=YiMN start lower bo arr lo rows n bs ws.
Proof.
intros P L.
unfold YiMN,YiMM,YhoA,Yho6,Yho5,YhoI,YhoG,YhoE,YhoF,YbE,Ym6.
change(@YVS F)with(fun s b p=>@YjKp F b p s).
cbv beta.
rewrite(@YjKq F bs pl lo P L);reflexivity.
Qed.
Import QTc.
Lemma YjKt {F}(start:state 64 F)lower bo arr pl lo rows n bs ws:YjKn bs pl ->YjKn bs lo ->Yepx start lower bo arr pl rows n bs ws=Yepx start lower bo arr lo rows n bs ws.
Proof.
intros P L.
unfold Yepx,Ym6.
change(@YVS F)with(fun s b p=>@YjKp F b p s).
cbv beta.
rewrite(@YjKq F bs pl lo P L);reflexivity.
Qed.
End QcsO.
Module Q6x.
Import Qbi QcD QTS QJb QcN QSj Q3J Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QFk Qdv QPT QbU Qan Qah QbJ QQ QUp QOF QyC Qbv QQA Qac Qai Qaf QJ QTc QDh QN Qat Qgu QG Qay Qbs Qd3 QhP QcO Qmq Qpf QMX Qra Qco QU4 QU QaC Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaC Qas QZ QU Qdv QbU QlD Qah QQ QOF Qnh Qbv Qxa QSa Qac Qai QJ Qj5 Qdl Qa5 QN QG Qay Qiz QHq Qww.
Import alignment.
Import Qdl Qj5 QSa QHq Qww QlD Qnh QaE Qa5.
Import panLang.
Import Q4Z QCG Q3R QYR QJ5 Q3D QYS QUj QZ.
  Import QcsO.
Theorem low_children_from_calls lo input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val key msg ptr tx log buf dir floor fence first(owns:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bo<=w2n arr ->Yaw site ->forall env0,Y03 start site env0(lower+1) ->YzY site tx log -> (exists pl0 rows0 n0 bo0 arr0 buf0,admission_cache env0 bs pl0 rows0 n0 bo0 arr0 tx log buf0) ->let entry:=set_locals ls(dec_clock site)in Ya site(strlit "sender")key ->Yl site msg 16=Word key ->aligned 3 key ->owns key 24 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Yif start lo ->Ybd start lo ->w2n YG<=w2n lo ->w2n lo<=w2n pl -> (forall b len,YS bs lo rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) -> (forall a,watch a ->w2n lo<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg) ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YenG bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->YbF site log/\YbX bs tx log bo arr floor ->YaW entry bs tx msg fence first owns ->Yeia site bs tx fence ->storage_before site tx fence ->Yfnb site bs pl rows n bo arr tx log buf ws dir floor fence ->YN6 site msg fence first ->QOF.YNM site bs tx msg fence first ->(Yl site msg 24=Word(n2w 0) ->Yhv site msg fence) -> ((ptr<>n2w 0 ->Yl site msg 32=Word ptr) /\(ptr=n2w 0 ->YejM site msg msg)) -> (ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) -> (sourceBase<=w2n ptr ->YjKM start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch) ->Yhpf start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->YjKc start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch -> (sourceBase<=w2n ptr ->YenH start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\ (sourceBase<=w2n ptr ->Yihf start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\ Yihg start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch.
Proof.
intros D start U P SeedHeads Digit Nib Sponge PlBefore Order SiteLinks env0 Via Owner(pl0&rs0&n0&bo0&arr0&buf0&Earlier)entry Sender SenderCell SenderAligned SenderOwned Cover DigL NibL SpL Lpl CoverL WatchAll At Enter Run Cut Layout JournalLayout Tables Cold Storage0 Seed Warm SenderRegion Empty Dest Safe Joint Create Steps.
pose proof(fun Low=>YjKN start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(Joint Low))as Views.
destruct JournalLayout as(Jnames&Geometry).
destruct Layout as(_&_&Target&_&Geo&_);destruct Geo as[? [KeyStart KeyEnd]KeyArray Buf ? Fit Floor].
assert(F88:88<=w2n YG)by(vm_compute;discriminate).
assert(BaseP:YjKn bs pl)by(unfold YjKn;lia).
assert(BaseL:YjKn bs lo)by(unfold YjKn;lia).
rewrite(YjKr start lower bo arr pl lo rows n bs ws BaseP BaseL)in Create.
pose proof(YiMO input ctxt s0 k lower bo arr lo rows n bs ws msg tx log buf dir floor fence first owns watch D U P DigL NibL SpL ltac:(lia)ltac:(lia)ltac:(lia) (fun a W=>proj1(WatchAll a W))CoverL(fun a W=>proj1(proj2(WatchAll a W)))Geometry(fun a W=>proj1(proj2(proj2(WatchAll a W))))ltac:(lia) (fun a W=>proj1(proj2(proj2(proj2(WatchAll a W)))))Create)as Watched.
rewrite<-(YjKs(set_clock k s0)lower bo arr pl lo rows n bs ws BaseP BaseL)in Watched.
pose proof(YjKP input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(fun en packet stop=>Y3l en bs tx msg fence first(Yaj owns packet stop) /\Yv7 en tx fence/\YbF en log/\Yhne en msg fence/\Yl en msg 24=Word(n2w 0) /\Yyl en msg/\YNM en bs tx msg fence first)_ D U P Nib Sponge PlBefore ltac:(lia)ltac:(lia)Cover(fun _ _ _ Facts=>conj(proj1 Facts)(conj(proj1(proj2(proj2 Facts)))(proj1(proj2(proj2(proj2(proj2(proj2 Facts)))))))) (YjKd input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch D U P SeedHeads Digit Nib Sponge PlBefore ltac:(lia)ltac:(lia)ltac:(lia)Geometry Cover Watched Steps))as Links.
split.
- intros Low;refine(Yfnh input ctxt s0 k lower bo arr pl rows n bs ws D U P site ls msg tx log buf dir floor fence first owns watch _ _(conj Buf(conj Fit Floor))Seed Warm _).
+refine(Yfnk input ctxt s0 k lower bo arr pl rows n bs ws D U P msg tx log buf dir floor fence first owns watch _ _(proj1(Views Low))).
*apply Cover;right;auto.
*intros a _ _ W;exact(conj(proj2(proj2(proj2(proj2(WatchAll a W)))))(proj1(proj2(WatchAll a W)))).
+intros a _ _ W;exact(proj2(proj2(proj2(proj2(WatchAll a W))))).
+assert(Nz:ptr<>n2w 0)by(intros ->;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia).
destruct Safe as[Bad|(_&Hi)];[contradiction|exists ptr;exact(conj Low(conj Hi(conj Target(proj1 Dest Nz))))].
- split.
{ intros Low;refine(Yihk input ctxt s0 k lower bo arr pl rows n bs ws D U P site ls msg tx log buf dir floor fence first owns watch(conj Buf(conj Fit Floor))Seed Warm _(YjKL input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch D U P ltac:(apply Cover;right;auto) (proj1(Views Low)) (proj2(Views Low)))).
assert(Nz:ptr<>n2w 0)by(intros ->;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia).
destruct Safe as[Bad|(_&Hi)];[contradiction|exists ptr;exact(conj Low(conj Hi(conj Target(proj1 Dest Nz))))]. }
intros route last packet stop base registered Origin Visit Body Time Named Zero Out Room Span Before Prefix Keys ZeroEntry GKeep ToRoute Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yhph input ctxt s0 k lower bo arr lo rows n bs ws msg tx log buf dir floor fence first owns watch D U P DigL NibL SpL ltac:(lia)ltac:(lia)ltac:(lia) (fun a W=>proj1(WatchAll a W))CoverL(fun a W=>proj1(proj2(WatchAll a W)))Geometry(fun a W=>proj1(proj2(proj2(WatchAll a W))))ltac:(lia) (fun a W=>proj1(proj2(proj2(proj2(WatchAll a W)))))Create)as Children.
rewrite<-(YjKt(set_clock k s0)lower bo arr pl lo rows n bs ws BaseP BaseL)in Children.
refine(Yiap start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch _(fun s packet stop=>YDn s bs tx log msg fence first(Yaj owns packet stop)) (fun s t packet stop=>Yhpg s t bs tx log msg fence first _)M _ Cover Links Children route last packet stop Origin Visit Body Time Named Zero Out Room Span Before _ _ _ _ Init).
+exact(YeV input ctxt s0 k QG.entry_call QG.entry_call start(strlit "evm_empty")D(reached_root _ _) (or_introl eq_refl)).
+intros lc rt Call.
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
pose proof(QOF.Yg3c site route bs tx msg fence first packet stop SenderRegion SFrame Room)as SRoute.
assert(SCall:QOF.YNM(set_locals lc(dec_clock route))bs tx msg fence first)by exact(Yhna route(set_locals lc(dec_clock route))_ _ _ _ _ eq_refl SRoute).
split;[|split;[exact(Yemv site route ls tx msg bs fence first packet stop owns Storage0 Cold Tables ltac:(apply Cover;left;left;right;right;right;right;right;auto)Prefix Room)|exact(conj(YmB Ybe entry _ route log(proj1(path_mapped _ _ _ _ M At))ltac:(split;reflexivity)ToRoute Jnames) (conj(Yhnn site route ls ptr msg fence packet stop Target(proj2 Dest)Empty Prefix Room Zero) (conj Zero(conj(Yhno site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Zero)SCall))))]].
exact(Yhnj site route ls ptr bs tx msg fence first packet stop owns(YJ _ _(proj1 M)_ _ Visit)ltac:(apply Cover;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Zero lc rt Call).
+exists key;split;[|split;[exact SenderAligned|exact SenderOwned]].
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
unfold Yl;rewrite(table_older_words _ _ _ _ SFrame);[exact SenderCell|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia.
+assert(E:ptr=n2w 0)by(rewrite Target in ZeroEntry;now injection ZeroEntry).
assert(Cache:Yn0 entry bs pl rows n bo arr tx log buf msg fence first).
{
destruct(Yiau start site env0(lower+1)bs pl rows n bo arr tx log buf msg fence first owns pl0 rs0 n0 bo0 arr0 buf0 M Via ltac:(lia)Tables Cover Warm Earlier)as(w&item&Gaps&Placed&Live&Sep&Rt).
exists w,item;refine(conj Gaps(conj Placed(conj(Yp3 site entry w item Live eq_refl eq_refl eq_refl)(conj Sep _)))).
destruct Rt as(h&past&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&Group&ND&Bounds).
exists h,past,fresh,warm;exact(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wa(conj(Ylx site entry h h _ _ Group(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _ _ _=>eq_refl)) (conj ND Bounds))))))))))))))). }
assert(History:YzY entry tx log).
{ destruct Owner as(Hist&Targets);split;[|exact Targets].
intros h j Hp Count off Member.
destruct(Hist h j Hp Count off Member)as(r&Slot&Row&Apart&Keys0).
exists r;exact(conj Slot(conj(YiL site entry h r eq_refl Row)(conj Apart Keys0))). }
assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge PlBefore)).
destruct(Yiaq entry bs pl rows n bo arr tx log buf msg fence first owns Tables Cover LowBs KeyStart ltac:(destruct Geometry as(_&LB&BA&AX&_);lia)Jnames Storage0 History Cache)as(world&kb&X&Old);exists world,kb,X.
destruct Prefix as[Hp New Al Span0 _ _ Dom Byte Older].
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiS2 entry route packet stop bs pl rows n bo arr tx log buf msg fence first world kb X Hp New Al Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a)Old).
+intros a b Eq(world&kb&X&Old);exists world,kb,X.
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiQc a b bs pl rows n bo arr tx log buf msg fence first world kb X BL ltac:(lia)Eq Old).
Qed.
Theorem wide_children_from_calls input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val key msg ptr tx log buf dir floor fence first(owns:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bo<=w2n arr ->Yaw site ->forall env0,Y03 start site env0(lower+1) ->YzY site tx log -> (exists pl0 rows0 n0 bo0 arr0 buf0,admission_cache env0 bs pl0 rows0 n0 bo0 arr0 tx log buf0) ->let entry:=set_locals ls(dec_clock site)in Ya site(strlit "sender")key ->Yl site msg 16=Word key ->aligned 3 key ->owns key 24 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) -> (forall a,watch a ->w2n pl<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg) ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YenG bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->YbF site log/\YbX bs tx log bo arr floor ->YaW entry bs tx msg fence first owns ->Yeia site bs tx fence ->storage_before site tx fence ->Yfnb site bs pl rows n bo arr tx log buf ws dir floor fence ->YN6 site msg fence first ->QOF.YNM site bs tx msg fence first ->(Yl site msg 24=Word(n2w 0) ->Yhv site msg fence) -> ((ptr<>n2w 0 ->Yl site msg 32=Word ptr) /\(ptr=n2w 0 ->YejM site msg msg)) -> (ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) -> (sourceBase<=w2n ptr ->YjKM start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch) ->Yhpf start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->YjKc start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch -> (sourceBase<=w2n ptr ->YenH start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\ (sourceBase<=w2n ptr ->Yihf start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\ Yihg start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch.
Proof.
intros D start U P Seeds Digit Nib Sponge PB Order Links env0 Via Owner Earlier entry Sender Cell Al Own Cover.
exact(low_children_from_calls pl input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val key msg ptr tx log buf dir floor fence first owns watch D U P Seeds Digit Nib Sponge PB Order Links env0 Via Owner Earlier Sender Cell Al Own Cover Digit Nib Sponge(N.le_refl _)Cover).
Qed.
End Q6x.
Module QcsP.
Import QfN Qka.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcB Qkq QOn QFJ QbKQ Qj5 QbU Qas Qat QfG Qeo Qmm Qbs Qae QZ QhN Qlh Qd7 QaG Qcd QaM Qdg QY Qab Qaj QaV QJ QG QQ QN QT Qac QaH Qfv QU Qah Qai Qbj Qba QbS ProtectedGlobal Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QO1 Qcd QRx.
Definition YjKu {F}(after:state 64 F)(p:prog 64)(en:state 64 F):=p=Yh guestFn_frame_start ->exists launch,reached YaA after Yce launch/\ reached Yce launch(Yh guestFn_frame_start)en/\ Yj en=Yj launch.
Import Qaw QbFq QbFp Qcn Qej Qb5 QbKT Q2C.
Theorem YjKv(track:Prop)(Q:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yaj base packet stop in let registered:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Q after -> (forall s t,Yj t=Yj s ->Q s ->Q t) -> (forall s t h,registered s ->table_heap_frame s t h h ->YfnF s t ->Q s ->Q t) -> (forall st,Q st ->track ->Yg8 st frame/\Yl st frame 16=Word(n2w 0)) -> (forall st rec,Q st ->track ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Y2G st frame(w2n rec+104)) -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (forall p en r z,Y6l after p en frame r ->YjKu after p en ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->(track ->p=Yh guestFn_frame_start ->Yl en frame 112=Word msg) ->((p=Ya1 \/p=Yh guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycr en/\Yf7B en frame/\Yl en frame 16=Word(n2w 0) /\YF en frame/\Yl en frame 112=Word msg) ->registered en ->(registered z/\forall a,watch a ->memory z a=memory en a) /\(track ->p=Ya1 ->Yl z frame 112=Word msg) /\(p=Ya1 ->Q z) /\(track ->p=Yh guestFn_frame_start ->(forall a,YfZv frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y2G z frame(w2n rec+104)))) -> (forall depth finish v handler done,reached YaA after Ya1 depth ->Yx depth=Yx after ->evaluate(Ya1,depth)=(YdN true v,finish) ->reached YaA after YkP handler ->Yj handler=Yj finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") -> (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YBm handler) ->YfnO after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(YkP,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init InitQ LiftQ HeapQ StackQ VectorQ Away Sites HandlerSite.
set(Good:=fun s=>registered s/\forall a,watch a ->memory s a=memory after a).
assert(Initial:Good after)by(split;[exact Init|reflexivity]).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycm _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yj t=Yj s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(Ygz s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)Fm)(W a A)). }
assert(Pass:forall p en r z,Y6l after p en frame r ->YjKu after p en ->reached YaA after p en ->evaluate(p,en)=(r,z) ->(track ->p=Yh guestFn_frame_start ->Yl en frame 112=Word msg) ->((p=Ya1 \/p=Yh guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycr en/\Yf7B en frame/\Yl en frame 16=Word(n2w 0) /\YF en frame/\Yl en frame 112=Word msg) ->Good en ->Good z/\(track ->p=Ya1 ->Yl z frame 112=Word msg) /\(p=Ya1 ->Q z) /\(track ->p=Yh guestFn_frame_start ->(forall a,YfZv frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y2G z frame(w2n rec+104)))).
{ intros p en r z Kind Direct To Ev StartLink Extra Placed[Reg W].
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Ev in T;cbn[snd]in T.
destruct(Sites p en r z Kind Direct To Ev ltac:(lia)W StartLink Extra Placed Reg)as((End&Same) &SavedLink);split;[|exact SavedLink].
split;[exact End|intros a A;exact(eq_trans(Same a A)(W a A))]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(MoveQ:forall s t,registered s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Reg Eq Dom Byte Qs.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(HeapQ s t h Reg _(conj Gl(fun _ _ a _=>f_equal(fun m=>m a)Mem))Qs);constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->(track ->Yl post frame 112=Word msg) ->Q post ->Good post ->Good last).
{ intros post To Ev Active PostLink PostQ(Reg&W).
destruct(YfnG input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ D U' P' (reached_trans _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as ToLaunch.
assert(G:Good en).
{ split;[exact RegEn|intros a A;destruct(Away a A)as(b&len&R&Fit);exact(eq_trans(Older b len a R Fit)(W a A))]. }
assert(Qen:Q en)by exact(LiftQ launch en In(HeapQ post launch h Reg HF Cells PostQ)).
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof Geometry as(ActiveEn&Fr&Empty&rec&Name&Low&Gap).
assert(StackEn:track ->Ya7 en frame rec)by(intro Yes;exact(conj ActiveEn(conj Name(conj Empty(proj1(StackQ en Qen Yes)))))).
assert(NameHead:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal(@globals _ _)Fh:globals head=globals mid);exact(Yfa1 en mid rec rv Me Name InitRun). }
assert(HeightField:Yetj frame(frame+n2w 16)%w)by(exists 16;split;[cbn;auto|reflexivity]).
assert(HeadFields:(forall a,YfZv frame a ->memory mid a=memory en a) ->track ->Yl head frame 16=Word(n2w 0) /\YF head frame/\Yl head frame 112=Word msg).
{ intros Keep Yes;split.
- change(Yl(Yj head)frame 16=Word(n2w 0));rewrite Fh.
exact(eq_trans(Keep _(or_introl HeightField))(proj2(StackQ en Qen Yes))).
- split;[change(YF(Yj head)frame);rewrite Fh;exact(Yfa0 en mid frame rv Me ActiveEn InitRun)|].
change(Yl(Yj head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(Keep _(or_intror eq_refl))(eq_trans MessageLink(PostLink Yes))). }
assert(Gh:Good head/\(track ->Ycr head/\Yf7B head frame/\Yl head frame 16=Word(n2w 0) /\YF head frame/\Yl head frame 112=Word msg)).
{ destruct(classic(Ykr en frame))as[IsQuiet|NQ].
- split.
+destruct(Quiet IsQuiet)as(R&K);split;[exact R|intros a A;destruct(Away a A)as(b&len&Rb&Fit);exact(eq_trans(K b len a Rb Fit)(W a A))].
+intro Yes;split.
2:{ split.
2:{ apply HeadFields;[|exact Yes]. intros a Field.
apply(proj2(Yd8m en mid frame rec rv Me Empty ActiveEn Name Fr Gap IsQuiet InitRun)).
exact(proj1(YfZw frame rec a Fr Gap Field)). }
exists rec;exact(conj NameHead(conj Low(Yf7A mid head frame _(f_equal memory Fh) (YfnQ en mid frame rec rv Me Empty Fr ActiveEn Name(VectorQ en rec Qen Yes Name)IsQuiet InitRun)))). }
exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya7(Yj head)frame rec);rewrite Fh.
exact(YdAr en mid frame rec rv Me Fr Gap(StackEn Yes)IsQuiet InitRun).
- assert(Writer:Y6l after(Yh guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
destruct(Pass _ en _ mid Writer(fun _=>ex_intro _ launch(conj ToLaunch(conj Entry In))) (reached_trans _ _ _ _ _ _ ToLaunch Entry)InitRun(fun T _=>eq_trans MessageLink(PostLink T)) (fun _=>Qen)ltac:(intros _ Eq;discriminate)G)as(Gmid&_&_&Fields).
split;[exact(Exit mid head Fh Gmid)|intro Yes].
split.
2:{ split;[exists rec;exact(conj NameHead(conj Low(Yf7A mid head frame _(f_equal memory Fh)(proj2(Fields Yes eq_refl)rec Name))))|].
exact(HeadFields(proj1(Fields Yes eq_refl))Yes). }
exact(Yfa2 start en mid head lower frame rec rv M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToLaunch Head)) (N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive))Fh Me(StackEn Yes)Fr Low Gap InitRun(fun a Fld=>proj1(Fields Yes eq_refl)a(or_introl Fld))). }
apply(Exit finish last Fend);refine(proj1(Pass driver head(Some(panSem.Return out))finish _ ltac:(intros Bad;discriminate Bad) (reached_trans _ _ _ _ _ _ ToLaunch Head)Drive ltac:(intros _ Bad;discriminate Bad)ltac:(intros[Bad|Bad];discriminate Bad) (fun T _=>proj2 Gh T)(proj1 Gh))).
right;split;[now left|eexists;reflexivity]. }
pose proof(proj1(proj2 Layout))as Active.
change(Good last).
destruct(YfnP after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+intro _T;unfold Yl;rewrite(f_equal fst Same:memory post=memory after);exact Link.
+exact(MoveQ after post Init Same(YbJ _ _ _ _ At)(Qbj.reached_byte_order _ _ _ _ At)InitQ).
+exact(Move after post Ma Same(YbJ _ _ _ _ At)(Qbj.reached_byte_order _ _ _ _ At)Initial).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
assert(Kind:Y6l after Ya1 depth frame(YdN raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
destruct(Pass _ _ _ _ Kind ltac:(intros Bad;discriminate Bad)Depth Body ltac:(intros _ Bad;discriminate Bad) (fun _=>MoveQ after depth Init Eq Dom Byte InitQ)ltac:(intros _ Bad;discriminate Bad)Gd)as(Gf&DepthLink&Qfinish&_).
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
destruct(HandlerSite depth finish v handler done Depth Eq Body Entry Same Msg Snap SavedBank WordsH Handler RegH)as(RegD&WordsD).
apply(Exit done last End);split;[exact RegD|intros a W;exact(eq_trans(WordsD a W)(WordsH a W))].
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*intro T;unfold Yl;rewrite(f_equal fst Same:memory post=memory finish);exact(DepthLink T eq_refl).
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(MoveQ finish post(proj1 Gf)Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact(Qfinish eq_refl)].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
Theorem YjKw input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yaj base packet stop in let registered:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (forall p en r z,Y6l after p en frame r ->YjKu after p en ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) -> (forall depth finish v handler done,reached YaA after Ya1 depth ->Yx depth=Yx after ->evaluate(Ya1,depth)=(YdN true v,finish) ->reached YaA after YkP handler ->Yj handler=Yj finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") -> (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YBm handler) ->YfnO after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(YkP,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(YjKv False(fun _=>True)input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Logic.I(fun _ _ _ _=>Logic.I) (fun _ _ _ _ _ _ _=>Logic.I) (fun _ _ Bad=>False_rect _ Bad) (fun _ _ _ Bad=>False_rect _ Bad)Away _ Handler).
intros p en r z Kind Direct To Ev T W _ _ _ Reg;split;[exact(Sites p en r z Kind Direct To Ev T W Reg)|split;[intros[]|split;[intros _;exact Logic.I|intros[]]]].
Qed.
Theorem YjKx input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yaj base packet stop in let registered:=fun s=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (forall p en r z,Y6l after p en frame r ->YjKu after p en ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) -> (forall depth finish v handler done,reached YaA after Ya1 depth ->Yx depth=Yx after ->evaluate(Ya1,depth)=(YdN true v,finish) ->reached YaA after YkP handler ->Yj handler=Yj finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") -> (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YBm handler) ->evaluate(YkP,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(YjKw input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away _ _).
- intros p en r z K Direct At Ev Time0 _;exact(Sites p en r z K Direct At Ev Time0).
- intros depth finish v h done Dp Eq Ev At Same Msg Snap _ _ Ex G;exact(Handler depth finish v h done Dp Eq Ev At Same Msg Snap Ex G).
Qed.
End QcsP.
Module QcsQ.
Import QcsP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QO1 QQA QwB Qca Qbm Qaw Qpz Qr7 Qfr Qg8 QFJ Qkx QcB QaQ QbKQ Qj5 QaC QbU Qas Qhj Qat QfG Qeo Qmm Qbs QZ QhN Qlh QaG QaM Qdg QY Qab QaV QJ QG QQ QN QT Qac QaH Qfv QU Qah Qai Qbj Qba QbS ProtectedGlobal Qa2.
Import QDi QI5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Ydl bo arr)).
Definition YjKy msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) (after last:state 64 F)(frame packet stop:word 64):=let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->scan after ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->YsN after msg bs ->YPp after msg stop ->registered after ->forall p en r z, (Y6l after p en frame r \/p=YkP/\~YBm en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\ ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->YjKu after p en ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en -> (registered z/\forall a,watch a ->memory z a=memory en a) /\ (p=Ya1 ->(exists v,r=YdN true v) ->scan en ->scan z).
Definition YjKz msg tx log buf dir floor fence first base watch:=forall after last frame packet stop,YjKy msg tx log buf dir floor fence first base watch after last frame packet stop.
End RegisteredTail.
Theorem YjL0 input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),base fence(w2n first-w2n fence) -> (forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg/\exists b len,base b len/\YC b len a) ->YjKz start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->Yfng start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P msg tx log buf dir floor fence first base watch SlabBase Watch Writers after last frame packet stop owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init.
pose proof(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init)as Sites.
refine(YjKx input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init _ _ _).
- intros a A;destruct(proj2(Watch a Pl Bo A))as(b&len&R&Within);exists b,len;split;[left;exact R|exact Within].
- intros p en r z Kind Direct To Ev Time Reg;exact(proj1(Sites p en r z(or_introl Kind)Direct To Ev Time Reg)).
- intros depth finish v handler done Depth Eq Body Entry Same Msg Snap Handler RegH.
pose proof(YaP _ _ _ _ Entry)as T;rewrite Run,Handler in T;cbn[snd]in T.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
assert(Slab:owns fence(w2n first-w2n fence))by(left;exact SlabBase).
pose proof(Yzg after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)(YbJ _ _ _ _ Depth)(Qbj.reached_byte_order _ _ _ _ Depth)Slab Scan)as Sd.
assert(ToHeap:forall s,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns ->registered s).
{ intros s(Gr&hp&parts&records&zones&old&fresh&index&H&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Gr|exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX]. }
pose proof(YaP _ _ _ _ Depth)as A;rewrite Run,Body in A;cbn[snd]in A.
assert(Kind:Y6l after Ya1 depth frame(YdN true v))by(left;split;[reflexivity|split;[exact Eq|exists true,v;reflexivity]]).
pose proof(proj2(Sites Ya1 depth _ finish(or_introl Kind)ltac:(intros Bad;discriminate Bad)Depth Body ltac:(lia)(ToHeap depth(proj1 Sd)))eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
assert(Sh:registered_scan_tables handler bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI handler msg).
{ refine(Yzg finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YI _ _ _ _ Body Md)_ _ _ _ Slab Sf); [exact(f_equal(@memory _ _)Same)|exact(f_equal(@globals _ _)Same)|exact(f_equal(@memaddrs _ _)Same)|exact(f_equal(@be _ _)Same)]. }
assert(Active:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Msg).
destruct(classic(YBm handler))as[Match|No].
2:{ assert(Auth:~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:Yd9 frame)by(apply Ylv;rewrite<-(proj2 Md);apply(Ycn depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&End&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd85 depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact(proj1(proj2 Layout))|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
exact(proj1(Sites YkP handler _ done(or_intror(conj eq_refl(conj No(conj Active(conj Hmsg(conj Sh(conj Auth eq_refl)))))))ltac:(intros Bad;discriminate Bad)Entry Handler ltac:(lia)RegH)). }
destruct(Ycm _ _ _ U P)as(U' &P').
destruct(YetE start handler done lower frame msg(ValWord frame)bs pl rows n bo arr tx log buf ws dir floor packet _ fence first owns M(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Entry)ltac:(pose proof(evaluate_clock _ _ _ _ Handler);lia) (proj1 Layout)Active Hmsg Match Handler Slab(proj1 Sh)(proj2 Sh))as((Result&_) &Words).
split;[exact(ToHeap done Result)|].
intros a Seen;apply Words;exact(proj1(Watch a Pl Bo Seen)).
Qed.
End QcsQ.
Module QcsR.
Import QcsQ QcsP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QZ QT Qca Qa2 Qmm QU QwB Qaw QbU Qbj Qkx QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm Qlh QFJ QhN QKn QUE Qd7 QJ QaV Qab Qaj QVI QCG QyO QO1 QcB Qkq QOn Qr7 Qfr Qj5 QbS Qfv QY QaQ QRx QN QG Qeo Qae Qbs Qba Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjL1 {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) :=forall after last frame packet stop,let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yihi after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->forall p en r z, (Y6l after p en frame r \/p=YkP/\~YBm en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\ ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->YjKu after p en ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->registered z ->Yaw en ->Yaw z.
Theorem YjL2 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->base fence(w2n first-w2n fence) ->YjKz start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjL1 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->Yihj start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros D start U P Slab Writers Sites after last frame packet stop owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA Final Links.
specialize(Sites after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA).
destruct ContextA as(Scan&Pl&Bo&ArrTx&Recipient&FreeHead).
specialize(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init).
set(Good:=fun s=>registered s/\Yaw s).
assert(Initial:Good after)by exact(conj Init Links).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycm _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yj t=Yj s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(Ygz s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
exact(Ycc s t Fm W). }
assert(Heap:forall s t h,registered s ->table_heap_frame s t h h ->Yaw s ->Yaw t).
{ intros s t h(Tables&_) [H T A S B G Dom Byte Keep].
pose proof Tables as(hp&os&fs&ws0&Ptr&_&_&_&_&_&Low&High&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
refine(Yf1j s t bs tx msg fence first h h owns h 0 Tables H T(N.le_refl _)ltac:(lia) (or_intror eq_refl)B G Dom Byte _).
intros x Bound _;exact(Keep x Bound). }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|exact(Heap s t hp(conj Group Cat)Fr W)]. }
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->Good post ->Yaw last).
{ intros post To Ev Active(Reg&W).
destruct(YfnG input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ D U' P' (reached_trans _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as ToLaunch.
assert(L:Yaw en)by exact(Ycc launch en In(Heap post launch h Reg HF W)).
assert(Time:lower<=clock mid).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ ToLaunch Entry))as A.
rewrite Run,InitRun in A;cbn[snd]in A;lia. }
assert(Gmid:Good mid).
{ destruct(classic(Ykr en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YeDj en mid frame rec rv hp YrX handler_catalog_keys ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed&K).
split;[|exact(Heap en mid hp RegEn Framed L)].
refine(Yhr en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me RegEn Owned Room Framed _ _);apply K;cbn;tauto.
- pose proof(reached_trans _ _ _ _ _ _ ToLaunch Entry)as Start.
assert(Direct:YjKu after(Yh guestFn_frame_start)en)by exact(fun _=>ex_intro _ launch(conj ToLaunch(conj Entry In))).
assert(K:Y6l after(Yh guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
pose proof(proj1(proj1(Writers _ _ _ _(or_introl K)Direct Start InitRun Time RegEn)))as R.
split;[exact R|exact(Sites _ en _ mid(or_introl K)Direct Start InitRun Time RegEn R L)]. }
destruct Gmid as(Rm&Lm).
apply(Ycc finish last Fend).
exact(Sites driver head(Some(panSem.Return out))finish(or_introl(or_intror(conj(or_introl eq_refl)(ex_intro _ out eq_refl))))ltac:(intros Bad;discriminate Bad) (reached_trans _ _ _ _ _ _ ToLaunch Head)Drive T(Ygz mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fh Rm) (Ygz last finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Fend)Final) (Ycc mid head Fh Lm)). }
pose proof(proj1(proj2 Layout))as Active.
destruct(YfnP after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(Move after post Ma Same(YbJ _ _ _ _ At)(Qbj.reached_byte_order _ _ _ _ At)Initial).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
pose proof(YaP _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(K:Y6l after Ya1 depth frame(YdN raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
pose proof(proj1(proj1(Writers _ _ _ _(or_introl K)ltac:(intros Bad;discriminate Bad)Depth Body ltac:(lia) (proj1 Gd))))as R.
pose proof(conj R(Sites _ depth _ finish(or_introl K)ltac:(intros Bad;discriminate Bad)Depth Body ltac:(lia) (proj1 Gd)R(proj2 Gd)))as Gf.
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
pose proof(YaP _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(Live:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
apply(Ycc done last End).
destruct(classic(YBm handler))as[Match|No].
{ refine(Yihb start handler done lower frame msg _ bs tx fence first owns M(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Entry)_(proj1 Layout)Live N Match Handler(or_introl Slab) (proj1 RegH)WordsH).
pose proof(evaluate_clock _ _ _ _ Handler);lia. }
assert(Auth:~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:Yd9 frame)by(apply Ylv;rewrite<-(proj2 Md);apply(Ycn depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd85 depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact(proj1(proj2 Layout))|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
assert(SlabOwned:owns fence(w2n first-w2n fence))by(left;exact Slab).
pose proof(Yzg after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte SlabOwned Scan)as Sd.
pose proof(proj2(Writers _ _ _ _(or_introl K)ltac:(intros Bad;discriminate Bad)Depth Body ltac:(lia)(proj1 Gd))eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(Yzg finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YI _ _ _ _ Body Md) (f_equal(@memory _ _)Same) (f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same)SlabOwned Sf)as Sh.
exact(Sites _ handler _ done(or_intror(conj eq_refl(conj No(conj Live(conj N(conj Sh(conj Auth eq_refl)))))))ltac:(intros Bad;discriminate Bad)Entry Handler ltac:(lia)RegH(Ygz last done _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym End)Final)WordsH).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
End QcsR.
Module QcsS.
Import QcsQ QcsR QcsP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ Qmm QU QbU Qkx QaG Qg8 Qdg QfG QyC Qlh QFJ QJ QCG QO1 Qfr Qj5 Qfv QaQ QN QG Qeo Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YjL3 {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) :=forall after last frame packet stop,let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmY after frame ->Yl after frame 112=panSem.Word msg ->Ydu after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yihi after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->forall p en r z, (Y6l after p en frame r \/p=YkP/\~YBm en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\ ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->YjKu after p en ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en -> (registered z/\forall a,watch a ->memory z a=memory en a) /\ (p=Ya1 ->(exists v,r=YdN true v) ->scan en ->scan z) /\ (Yaw en ->Yaw z).
Theorem YjL4 {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:YjL3 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YjKz start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch/\ YjL1 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros Joint;split.
- unfold YjKz,YjKy;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init p en r z Kind Direct To Ev Time Reg.
destruct(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init(conj Scan(conj Pl(conj Bo(conj ArrTx(conj Recipient FreeHead)))))p en r z Kind Direct To Ev Time Reg)as(Returned&Raise&_).
exact(conj Returned Raise).
- unfold YjL1;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA p en r z Kind Direct To Ev Time Reg _.
exact(proj2(proj2(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA p en r z Kind Direct To Ev Time Reg))).
Qed.
End QcsS.
Module QcsT.
Import QcsQ QcsS QcsR.
Import Qbi QcD QTS QJb QcN QSj Q3J Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QFk Qdv QPT QbU Qan Qah QbJ QQ QUp QOF QyC Qbv QQA Qac Qai Qaf QJ QTc QDh QN Qat Qgu QG Qay Qbs Qd3 QhP QcO Qmq Qpf QMX Qra Qco QU4 QU QaC Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaC Qas QZ QU Qdv QbU QlD Qah QQ QOF Qnh Qbv Qxa QSa Qac Qai QJ Qj5 Qdl Qa5 QN QG Qay Qiz QHq Qww.
Import alignment.
Import Qdl Qj5 QSa QHq Qww QlD Qnh QaE Qa5.
Import panLang.
Import Q4Z QCG QJ5 Q3D QYS QUj QZ.
Definition YjL5(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch:=Yepx start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(fun en packet stop=>Y3l en bs tx msg fence first(Yaj owns packet stop) /\Yv7 en tx fence/\YbF en log/\Yhne en msg fence/\Yl en msg 24=Word(n2w 0) /\Yyl en msg/\YNM en bs tx msg fence first) (fun st packet stop=>YDn st bs tx log msg fence first(Yaj owns packet stop)).
Definition YjL6(start:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch:=YjKO start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(fun st packet stop=>YDn st bs tx log msg fence first(Yaj owns packet stop)).
  Theorem low_children_from_calls lo input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val key msg ptr tx log buf dir floor fence first(owns:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bo<=w2n arr ->Yaw site ->forall env0,Y03 start site env0(lower+1) ->YzY site tx log -> (exists pl0 rows0 n0 bo0 arr0 buf0,admission_cache env0 bs pl0 rows0 n0 bo0 arr0 tx log buf0) ->let entry:=set_locals ls(dec_clock site)in Ya site(strlit "sender")key ->Yl site msg 16=Word key ->aligned 3 key ->owns key 24 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Yif start lo ->Ybd start lo ->w2n YG<=w2n lo ->w2n lo<=w2n pl -> (forall b len,YS bs lo rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) -> (forall a,watch a ->w2n lo<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg) ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YenG bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->YbF site log/\YbX bs tx log bo arr floor ->YaW entry bs tx msg fence first owns ->Yeia site bs tx fence ->storage_before site tx fence ->Yfnb site bs pl rows n bo arr tx log buf ws dir floor fence ->YN6 site msg fence first ->QOF.YNM site bs tx msg fence first ->(Yl site msg 24=Word(n2w 0) ->Yhv site msg fence) -> ((ptr<>n2w 0 ->Yl site msg 32=Word ptr) /\(ptr=n2w 0 ->YejM site msg msg)) -> (ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) -> (sourceBase<=w2n ptr ->YjL3 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch) ->YjL5 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->YjL6 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch -> (sourceBase<=w2n ptr ->YenH start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\ (sourceBase<=w2n ptr ->Yihf start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\ Yihg start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch.
Proof.
intros D start U P SeedHeads Digit Nib Sponge PlBefore Order SiteLinks env0 Via Owner(pl0&rs0&n0&bo0&arr0&buf0&Earlier)entry Sender SenderCell SenderAligned SenderOwned Cover DigL NibL SpL Lpl CoverL WatchAll At Enter Run Cut Layout JournalLayout Tables Cold Storage0 Seed Warm SenderRegion Empty Dest Safe Joint Create Steps.
pose proof(fun Low=>YjL4 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(Joint Low))as Views.
destruct JournalLayout as(Jnames&Geometry).
destruct Layout as(_&_&Target&_&Geo&_);destruct Geo as[? [KeyStart KeyEnd]KeyArray Buf ? Fit Floor].
pose proof(YjKP input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch(fun en packet stop=>Y3l en bs tx msg fence first(Yaj owns packet stop) /\Yv7 en tx fence/\YbF en log/\Yhne en msg fence/\Yl en msg 24=Word(n2w 0) /\Yyl en msg/\YNM en bs tx msg fence first)_ D U P Nib Sponge PlBefore ltac:(lia)ltac:(lia)Cover(fun _ _ _ Facts=>conj(proj1 Facts)(conj(proj1(proj2(proj2 Facts)))(proj1(proj2(proj2(proj2(proj2(proj2 Facts))))))))Steps)as Links.
split.
- intros Low;refine(Yfnh input ctxt s0 k lower bo arr pl rows n bs ws D U P site ls msg tx log buf dir floor fence first owns watch _ _(conj Buf(conj Fit Floor))Seed Warm _).
+refine(YjL0 input ctxt s0 k lower bo arr pl rows n bs ws D U P msg tx log buf dir floor fence first owns watch _ _(proj1(Views Low))).
*apply Cover;right;auto.
*intros a _ _ W;exact(conj(proj2(proj2(proj2(proj2(WatchAll a W)))))(proj1(proj2(WatchAll a W)))).
+intros a _ _ W;exact(proj2(proj2(proj2(proj2(WatchAll a W))))).
+assert(Nz:ptr<>n2w 0)by(intros ->;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia).
destruct Safe as[Bad|(_&Hi)];[contradiction|exists ptr;exact(conj Low(conj Hi(conj Target(proj1 Dest Nz))))].
- split.
{ intros Low;refine(Yihk input ctxt s0 k lower bo arr pl rows n bs ws D U P site ls msg tx log buf dir floor fence first owns watch(conj Buf(conj Fit Floor))Seed Warm _(YjL2 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch D U P ltac:(apply Cover;right;auto) (proj1(Views Low)) (proj2(Views Low)))).
assert(Nz:ptr<>n2w 0)by(intros ->;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia).
destruct Safe as[Bad|(_&Hi)];[contradiction|exists ptr;exact(conj Low(conj Hi(conj Target(proj1 Dest Nz))))]. }
intros route last packet stop base registered Origin Visit Body Time Named Zero Out Room Span Before Prefix Keys ZeroEntry GKeep ToRoute Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(Yiap start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch _(fun s packet stop=>YDn s bs tx log msg fence first(Yaj owns packet stop)) (fun s t packet stop=>Yhpg s t bs tx log msg fence first _)M _ Cover Links Create route last packet stop Origin Visit Body Time Named Zero Out Room Span Before _ _ _ _ Init).
+exact(YeV input ctxt s0 k QG.entry_call QG.entry_call start(strlit "evm_empty")D(reached_root _ _) (or_introl eq_refl)).
+intros lc rt Call.
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
pose proof(QOF.Yg3c site route bs tx msg fence first packet stop SenderRegion SFrame Room)as SRoute.
assert(SCall:QOF.YNM(set_locals lc(dec_clock route))bs tx msg fence first)by exact(Yhna route(set_locals lc(dec_clock route))_ _ _ _ _ eq_refl SRoute).
split;[|split;[exact(Yemv site route ls tx msg bs fence first packet stop owns Storage0 Cold Tables ltac:(apply Cover;left;left;right;right;right;right;right;auto)Prefix Room)|exact(conj(YmB Ybe entry _ route log(proj1(path_mapped _ _ _ _ M At))ltac:(split;reflexivity)ToRoute Jnames) (conj(Yhnn site route ls ptr msg fence packet stop Target(proj2 Dest)Empty Prefix Room Zero) (conj Zero(conj(Yhno site route ls ptr msg packet stop Target(proj2 Dest)Prefix Room Zero)SCall))))]].
exact(Yhnj site route ls ptr bs tx msg fence first packet stop owns(YJ _ _(proj1 M)_ _ Visit)ltac:(apply Cover;left;left;left;auto)Cold Tables Target(proj2 Dest)Prefix Room ltac:(lia)Named Zero lc rt Call).
+exists key;split;[|split;[exact SenderAligned|exact SenderOwned]].
assert(SFrame:table_heap_frame site route packet stop)by(destruct Prefix;constructor;assumption).
unfold Yl;rewrite(table_older_words _ _ _ _ SFrame);[exact SenderCell|].
rewrite Yo by(pose proof(w2n_lt packet);lia);lia.
+assert(E:ptr=n2w 0)by(rewrite Target in ZeroEntry;now injection ZeroEntry).
assert(Cache:Yn0 entry bs pl rows n bo arr tx log buf msg fence first).
{
destruct(Yiau start site env0(lower+1)bs pl rows n bo arr tx log buf msg fence first owns pl0 rs0 n0 bo0 arr0 buf0 M Via ltac:(lia)Tables Cover Warm Earlier)as(w&item&Gaps&Placed&Live&Sep&Rt).
exists w,item;refine(conj Gaps(conj Placed(conj(Yp3 site entry w item Live eq_refl eq_refl eq_refl)(conj Sep _)))).
destruct Rt as(h&past&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&Group&ND&Bounds).
exists h,past,fresh,warm;exact(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wa(conj(Ylx site entry h h _ _ Group(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _ _ _=>eq_refl)) (conj ND Bounds))))))))))))))). }
assert(History:YzY entry tx log).
{ destruct Owner as(Hist&Targets);split;[|exact Targets].
intros h j Hp Count off Member.
destruct(Hist h j Hp Count off Member)as(r&Slot&Row&Apart&Keys0).
exists r;exact(conj Slot(conj(YiL site entry h r eq_refl Row)(conj Apart Keys0))). }
assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge PlBefore)).
destruct(Yiaq entry bs pl rows n bo arr tx log buf msg fence first owns Tables Cover LowBs KeyStart ltac:(destruct Geometry as(_&LB&BA&AX&_);lia)Jnames Storage0 History Cache)as(world&kb&X&Old);exists world,kb,X.
destruct Prefix as[Hp New Al Span0 _ _ Dom Byte Older].
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiS2 entry route packet stop bs pl rows n bo arr tx log buf msg fence first world kb X Hp New Al Span0 Dom Byte GKeep BL ltac:(lia) (fun a _=>Older a)Old).
+intros a b Eq(world&kb&X&Old);exists world,kb,X.
destruct Geometry as(BL&LB&BA&AX&_).
exact(YiQc a b bs pl rows n bo arr tx log buf msg fence first world kb X BL ltac:(lia)Eq Old).
Qed.
Theorem wide_children_from_calls input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val key msg ptr tx log buf dir floor fence first(owns:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bo<=w2n arr ->Yaw site ->forall env0,Y03 start site env0(lower+1) ->YzY site tx log -> (exists pl0 rows0 n0 bo0 arr0 buf0,admission_cache env0 bs pl0 rows0 n0 bo0 arr0 tx log buf0) ->let entry:=set_locals ls(dec_clock site)in Ya site(strlit "sender")key ->Yl site msg 16=Word key ->aligned 3 key ->owns key 24 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) -> (forall a,watch a ->w2n pl<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg) ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,entry)=(Some(panSem.Return val),ret) ->lower<=clock ret ->YenG bo arr pl rows n bs ws entry msg ptr tx log buf dir floor fence first ->YbF site log/\YbX bs tx log bo arr floor ->YaW entry bs tx msg fence first owns ->Yeia site bs tx fence ->storage_before site tx fence ->Yfnb site bs pl rows n bo arr tx log buf ws dir floor fence ->YN6 site msg fence first ->QOF.YNM site bs tx msg fence first ->(Yl site msg 24=Word(n2w 0) ->Yhv site msg fence) -> ((ptr<>n2w 0 ->Yl site msg 32=Word ptr) /\(ptr=n2w 0 ->YejM site msg msg)) -> (ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs) -> (sourceBase<=w2n ptr ->YjL3 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch) ->YjL5 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch ->YjL6 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first owns watch -> (sourceBase<=w2n ptr ->YenH start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\ (sourceBase<=w2n ptr ->Yihf start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch) /\ Yihg start lower bo arr pl rows n bs ws entry msg tx log buf dir floor fence first owns watch.
Proof.
intros D start U P Seeds Digit Nib Sponge PB Order Links env0 Via Owner Earlier entry Sender Cell Al Own Cover.
exact(low_children_from_calls pl input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val key msg ptr tx log buf dir floor fence first owns watch D U P Seeds Digit Nib Sponge PB Order Links env0 Via Owner Earlier Sender Cell Al Own Cover Digit Nib Sponge(N.le_refl _)Cover).
Qed.
End QcsT.
Module QEA.
Import QcsS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzM QdB Qq7 QJ Qaa Qab QN QT Qay Qln QuD Qdl Qxa.
Open Scope N_scope.
Import Qat QZ.
Import Qiz.
Import Qa8 Qau QaT Q2B QBs Q3i Qhj.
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
Import QeL QJ SiteTracker QU QN QT.
Import QZ Qaa QbY Qc7 Qgn QaM Qab QXc.
Import QaL QaZ QaP.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qat Qau QBs QDo Q3h.
Import QaC Qas QHR QaE QbM Qbs Q2h QTy Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa9 Qdv Q3Q QcB Qj5 Qco Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b QEm QVJ Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QOF QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD Qnh QSa QHq Qww QJ5 Q3D QYS QSr QZ7 QcsT.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YjL7(bo arr pl rows n bs raw stable tx log buf:word 64)(floor:N)(msg fence first:word 64)(owns:word 64->N->Prop) (held:word 64->word_lab 64->Prop):YbX bs tx log bo arr floor ->Yal bs tx ->w2n(YD bs)+64<=w2n bo ->w2n pl+64<=w2n bs ->w2n tx<=w2n msg -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns bo(Ydl bo arr) -> (forall l,l=raw \/l=stable ->owns l 24/\w2n bo+88<=w2n l/\w2n l+24<=w2n msg) -> (forall p v,held p v ->(exists b len,owns b len/\YC b len p/\w2n log+YP<=w2n b/\w2n(YD bs)+64<=w2n b) /\ w2n p+8<=w2n msg) ->forall a,Y5Y pl bo raw stable held a ->w2n pl<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg.
Proof.
intros(G1&G2&G3&G4&G5) (K1&K2)KeyBo Pl Msg Cover Rec Heads Held a W.
assert(Bmsg:w2n msg<dimword 64)by apply w2n_lt.
assert(PlCase:forall off,off=48 \/off=56 ->a=(pl+n2w off)%w ->w2n pl<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ intros off O ->;assert(E:w2n(pl+n2w off)%w=w2n pl+off)by(apply Yo;destruct O as[-> | ->];lia).
rewrite E;split;[lia|split;[|split;[|split;[left|]]]];try(destruct O as[-> | ->];lia).
exists pl,64;split;[apply Cover;left;left;right;left;auto|unfold YC;rewrite E;destruct O as[-> | ->];lia]. }
assert(BoCase:forall off,off=32 \/off=40 \/off=56 \/off=64 \/off=72 ->a=(bo+n2w off)%w ->w2n pl<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ intros off O ->;assert(B:off<=72)by lia;clear O;assert(E:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yo;lia).
rewrite E;split;[lia|split;[|split;[lia|split;[right;lia|lia]]]].
exists bo,(Ydl bo arr);split;[exact Rec|unfold YC,Ydl;rewrite E;lia]. }
assert(Head:forall l,l=raw \/l=stable ->header_word l a ->w2n pl<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ intros l Which(off&O& ->);destruct(Heads l Which)as(H1&H2&H3).
assert(B:off<=16)by lia;clear O;assert(E:w2n(l+n2w off)%w=w2n l+off)by(apply Yo;lia).
rewrite E;split;[lia|split;[|split;[lia|split;[right;lia|lia]]]].
exists l,24;split;[exact H1|unfold YC;rewrite E;lia]. }
destruct W as[E|[E|[E|[E|[E|[E|(v&E)]]]]]].
- destruct E as[<-|[<-|[<-|[<-|[]]]]];[apply(PlCase 48)|apply(PlCase 56)|apply(BoCase 56)|apply(BoCase 64)];auto 6.
- apply(BoCase 32);auto.
- apply(BoCase 40);auto.
- apply(BoCase 72);auto 6.
- exact(Head raw(or_introl eq_refl)E).
- exact(Head stable(or_intror eq_refl)E).
- destruct(Held a v E)as((b&len&O& (C1&C2) &L1&L2) &Top).
split;[lia|split;[exists b,len;split;[exact O|split;assumption]|split;[lia|split;[right;lia|exact Top]]]].
Qed.
  Definition YJo(start site:S)ls(packet key:word 64) (bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs tx log buf dir:word 64)(floor:N)(msg ptr fence first:word 64)(owns:word 64->N->Prop)(held:word 64->word_lab 64->Prop):=let V:=Yh6 raw rdata rcap stable sdata scap in let s:=set_locals ls(dec_clock site)in YenG bo arr pl rows n bs c s msg ptr tx log buf dir floor fence first/\ (Ya site(strlit "sender")key/\Yl site msg 16=Word key/\aligned 3 key/\owns key 24) /\ ((forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns bo(Ydl bo arr) /\(forall b len,V b len ->owns b len/\w2n bo+88<=w2n b) /\w2n raw+24<=w2n msg/\w2n stable+24<=w2n msg/\ forall p v,held p v ->w2n p+8<=w2n msg) /\ (YaW s bs tx msg fence first owns/\Yeia site bs tx fence/\storage_before site tx fence/\ Yfnb site bs pl rows n bo arr tx log buf c dir floor fence/\YN6 site msg fence first/\ QOF.YNM site bs tx msg fence first/\(Yl site msg 24=Word(n2w 0) ->Yhv site msg fence) /\ ((ptr<>n2w 0 ->Yl site msg 32=Word ptr) /\(ptr=n2w 0 ->YejM site msg msg)) /\ (ptr=n2w 0 \/sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs)) /\ (Yaw site/\Ylu bo arr pl rows n bs(fun x=>x=c)site/\ YbF site log/\FLOOKUP(globals site)(strlit "bal_key_buf")=Some(ValWord buf)) /\ (Yao site bo 40 raw/\Yao site bo 72 stable/\Yl site bo 32=Word rcs/\ YHK site raw rdata rn rcap packet/\YHK site stable sdata sn scap packet/\ YU raw 24 stable 24/\YU rdata(8*rcap)stable 24/\ forall p v,held p v ->memory site p=v) /\ YjKj start bo arr bs pl tx log buf floor msg packet owns held.
  Definition YjL8(start:S)lower(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs tx log buf dir:word 64)(floor:N)(msg ptr fence first:word 64)(owns:word 64->N->Prop)(held:word 64->word_lab 64->Prop):=let watch:=Y5Y pl bo raw stable held in(sourceBase<=w2n ptr ->YjL3 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch) /\ YjL5 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch/\ YjL6 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch.
End QEA.
Module Q5n.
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
Import QDs Qau Qa8 Qae QbG Qa0 Qdi QaT Qbl QJ Qab QT QpS.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeF QEK.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QLi QnE Qd6 QaDv.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6B Qab Q4K QdB Qeu QeN Qb2 Qay.
Import Parameters.
Import Qgd Qfw Qe6 QoN Qel.
  Lemma YjL9 {F}(s:state 64 F)floor:YUh s floor ->forall dir idx,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->FLOOKUP(globals s)(Yag false)=Some(ValWord idx) ->floor<=w2n dir/\ floor<=w2n idx.
Proof.
intros(lo&buf&stop&Bound&_&_&_&_&Tables)dir idx D I.
destruct Tables as(next&Name&Space&_&after&Index&_).
change(FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord lo))in Name.
change(FLOOKUP(globals s)(Yag false)=Some(ValWord next))in Index.
rewrite D in Name;injection Name as<-;rewrite I in Index;injection Index as<-;lia.
Qed.
Theorem YjLA {F}(s:state 64 F)bs pl rows n bo arr floor:sourceBase<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n arr ->YGT s bs pl rows n bo arr ->YUh s floor ->exists hp directory last buf,let parts:=Y7J directory last hp in YcW s hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\ Yw3 directory(fun _=>False)(fun _ _ _ _=>False)floor/\ w2n arr+128<=w2n directory/\floor<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ Y5d s hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\ YcL parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\ YcL parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\ YcL parts(fun _=>False)(fun _ _ _ _=>False)(YD bs)52/\ (forall cell,88<=w2n cell ->w2n cell+8<=w2n bs ->YcL parts(fun _=>False)(fun _ _ _ _=>False)cell 8) /\ (forall b len,YeK s hp directory parts(fun _=>False)(fun _ _ _ _=>False)b len ->floor<=w2n b) /\ (forall b len,88<=w2n b ->24<=len ->w2n b+len<=floor ->YcL parts(fun _=>False)(fun _ _ _ _=>False)b len).
Proof.
intros Low B K Prepared Built.
destruct(YeA3 s bs pl rows n bo arr Low B K Prepared)as(hp&directory&last&buf&Dir&Floor&Range&Key&Views&Block&Buffer&Scratch&Cells).
pose proof Built as(lo&key&stop&Before&Ptr&_&Limit&_&Init).
pose proof(Ycxj s builder_rows key lo Init)as Ext.
destruct Init as(next&Name&Extent&_&after&Index&_).
change(FLOOKUP(globals s)(Yag false)=Some(ValWord next))in Index.
destruct(YjL9 s floor Built directory next(proj1(proj2 Dir))Index)as(Front&_).
assert(Fit:floor<=w2n hp).
{ pose proof(proj1 Dir)as H;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
lia. }
assert(A:Yw3 directory(fun _=>False)(fun _ _ _ _=>False)floor)by(split;[exact Front|split;intros;contradiction]).
assert(Early:forall cell,88<=w2n cell ->w2n cell+8<=w2n bs ->YcL(Y7J directory last hp)(fun _=>False)(fun _ _ _ _=>False)cell 8).
{ intros cell Base End;split;[|split;intros;contradiction].
destruct(proj1 Block)as(b&len&Seg&_&Upper).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len Seg)as(_&_&Top).
pose proof(proj1 Floor)as After.
exists(n2w 88:word 64),(w2n bs+80-88);unfold Y7J,sourceBase in*;change(w2n(n2w 88:word 64))with 88;repeat split;try lia;left;lia. }
exists hp,directory,last,buf;cbn zeta.
refine(conj Dir(conj A(conj(proj1 Floor)(conj Fit(conj Key(conj Views(conj Block(conj Buffer(conj Scratch(conj Early _)))))))))).
split.
- intros b len;apply(Yvv s hp directory _ _ _ floor(proj2(proj2(proj2(proj2(proj2 Dir)))))A).
- intros b len Base Size End;split;[|split;intros;contradiction].
exists b,len;split;[unfold Y7J;repeat split;try lia;left;lia|lia].
Qed.
End Q5n.
Module QZp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB QoN Qq7 QcJ QJ Qae Qai Qab Qan QG QN QT Qad Qay Qln QuD QfQ Qxa Qb8 Qgd Q4K QJ0 QJZ.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz.
Import QbO Qa8 Qau QbG QaT Qbh Qbl Q2B QcA Qcy QBs QGi Q3i.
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
Import QeL QJ SiteTracker QG QN QT QY Qai Qad Qae.
Import QZ Qan QbY Qc7 Qgn QaM Qab QXc.
Import QGi QaP.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qat Qau QBs QDo Q3h QpL.
Import Qas QHR Qkf QlS QbM Qbs Q2h QTy QnN Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q Q2T QcB Qj5 QgL Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b QEm Q42 Q1N Q4C QVJ Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QN7 Q5n QfU Qgt Qcg Qk7 QbG.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma YjLB {F}(s:state 64 F)bs(V:word 64->N->Prop)lo:sourceBase<=w2n bs ->YsG s bs ->w2n(YD bs)<=lo ->(forall b len,V b len ->lo<=w2n b) ->YuN s bs(fun items=>forall r,List.In r items ->Yav V r).
Proof.
intros Low(Room&Key&Order)Before Vs hp items Bind Ready r In b len c k Vb Sg.
destruct(Yclk s bs(YD bs)(block_rows++[YaJ])(Yab bs(n2w 80))ltac:(lia)Ycli Order)as(initial&Fields&Ordered).
assert(Eq:items=initial).
{ apply(Yvu s hp(YD bs)bs _ items initial Bind Fields Ready).
intros item I;destruct(Yclm s _ _ _ item Ordered I)as(stop&_&Max&R);exact(Ycla s stop _ item R Max). }
subst items;destruct(Yclm s _ _ _ r Ordered In)as(stop&_&Max&R).
pose proof(Ydo s stop r c k R Sg)as(_&End);pose proof(Vs b len Vb);unfold YU;lia.
Qed.
  Theorem YjLC input ctxt s0 k sys lower b bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body sys ->lower<=clock sys ->YbT b bo arr pl rows n bs ws ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->YhnY b bs pl rows n bo arr ws/\ exists raw rdata stable sdata rcs,Yl b bo 40=Word raw/\Yl b bo 72=Word stable/\Yl b bo 32=Word rcs/\w2n arr+128<=w2n stable/\w2n rdata+128<=w2n arr/\ YJ5 start bo arr pl rows n bs ws raw rdata 0 16 stable sdata 0 16 rcs b.
Proof.
intros D start U P At Site Cut Cat Wn.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Sys.
pose proof(YhnZ input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Sys Cut U P At eq_refl Cat)as Seed.
split;[exact Seed|].
pose proof Seed as(rcs&count&raw&rdata&stable&sdata&F&I&Space&Size&Head&End&Stable&Data&Lw&Sw&_).
pose proof(Yevp input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Sys Cut U P At eq_refl Cat)as Rows.
destruct(Y9x input ctxt s0 k sys lower b b bs pl rows n bo arr ws D Sys Cut U P At eq_refl Cat)as(Base&Tables&KeyBo).
pose proof(YiqE input ctxt s0 k b sys lower bs arr D U P At Site Cut(proj1(proj1 Cat)))as Live.
destruct(Ycxi input ctxt s0 k sys lower D Sys Cut U P)as(b1&first&hdr&bo1&arr1&pl1&rows1&n1&bs1&At1&Body1&Frame&_&J&W&KeyEnd&Low&Group&Builder).
pose proof(Yfo start b b1(evaluate_decls_functions _ guestAst s0 D)At At1)as<-.
change(YFw(Yj first)bo1 arr1(n2w 0))in J;rewrite Frame in J;change(YFw b bo1 arr1(n2w 0))in J.
change(YsG(Yj first)bs1)in Group;rewrite Frame in Group;change(YsG b bs1)in Group.
change(YUh(Yj first)(w2n arr1+128))in Builder;rewrite Frame in Builder;change(YUh b(w2n arr1+128))in Builder.
pose proof(Ym4 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ At Body1)(reached_root _ _))as Key.
change(installed_key_address(Yj first))in Key;rewrite Frame in Key;change(installed_key_address b)in Key.
pose proof(Ycxr b b hdr bs1 pl1 rows1 n1 bo1 arr1 eq_refl W Group KeyEnd Low Key J Builder)as Prepared.
pose proof(proj1(proj2 W))as EB;pose proof(proj1(proj1 Cat))as EB1;rewrite EB1 in EB;injection EB as<-.
pose proof J as(h&key&log&hdr0&tab&_&_&_&_&_&_&_&After& (Bo&_&_&F0) &_).
rewrite(proj1 F)in Bo;injection Bo as<-.
destruct(F0 56 arr1(or_introl eq_refl))as(_&_&Arr).
destruct(proj2(proj2(proj2 F))56 arr ltac:(cbn;tauto))as(_&_&Req).
rewrite Req in Arr;injection Arr as<-.
destruct(proj2(proj2(proj2 F))40 raw ltac:(cbn;tauto))as(_&Praw).
destruct(proj2(proj2(proj2 F))72 stable ltac:(cbn;tauto))as(_&Pstable).
destruct(proj2(proj2(proj2 F))32 rcs ltac:(cbn;tauto))as(_&_&Prcs).
pose proof W as(_&_&_&_&Rlow&Rhi&_);pose proof(proj1(proj2 Group))as Gap.
destruct(YjLA b bs pl1 rows1 n1 bo arr(w2n sdata+128)ltac:(lia)Gap ltac:(lia)Prepared I)as(hp&dir&last&buf&Dir&Floor&Range&Fit&Buf&Views&Block&Buffer&Scratch&Cells&Reads&Protect).
pose proof(proj1 Dir)as H.
assert(Lim:w2n hp<=w2n Yy).
{ destruct I as(lo&bf&stop&_&Q&_& (_&L) &_);unfold Yn in Q,H;rewrite H in Q;injection Q as<-;exact L. }
assert(BsBo:w2n bs+80<=w2n bo)by lia.
assert(VLow:forall b0 len,Yh6 raw rdata 16 stable sdata 16 b0 len ->w2n bo+88<=w2n b0/\24<=len/\w2n b0+len<=w2n sdata+128)by(intros b0 len[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
exists raw,rdata,stable,sdata,rcs.
split;[exact(proj2 Praw)|split;[exact(proj2 Pstable)|split;[exact Prcs|split;[exact Stable|split;[exact End|]]]]].
split;[exact Live|exists hp;split;[exact Lim|split;[|split;[exact Rows|exact Prcs]]]].
split;[exact H|split;[exact Cat|split;[exact Praw|split;[exact Pstable|]]]].
split;[repeat split;first[exact(proj1 Lw)|exact(proj1(proj2 Lw))|exact(proj2(proj2 Lw))|lia]|].
split;[repeat split;first[exact(proj1 Sw)|exact(proj1(proj2 Sw))|exact(proj2(proj2 Sw))|lia]|].
split;[unfold YU;lia|split;[unfold YU;lia|split]].
- split;[intros b0 len V;exact(proj1(VLow b0 len V))|split;[|split]].
+refine(YjLB b bs _(w2n bo+88)Base Tables ltac:(lia)_);intros b0 len V;exact(proj1(VLow b0 len V)).
+intros r Nm Ready b0 len c q V Sg.
pose proof(proj2(YjL9 b _ I dir(Yq r) (proj1(proj2 Dir))Nm))as Lo.
pose proof(Yt3 b hp r Ready c q Sg);pose proof(VLow b0 len V);unfold YU;lia.
+exists dir,(Y7J dir last hp),(fun _=>False),(fun _ _ _ _=>False),buf,(w2n sdata+128);split.
*split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Buf|split;[lia|split;[exact Block|split;[|split;[exact Buffer|exact Scratch]]]]]]]]].
destruct(YhnT input ctxt s0 k b sys lower D At Site Cut U P)as(b9&a9&p9&r9&n9&bs9&w9&Ws9&_&Sp9&Lo9&Cat9).
rewrite Wn in Ws9;injection Ws9 as<-.
pose proof(proj1(proj1 Cat9))as E9;rewrite(proj1(proj1 Cat))in E9;injection E9 as<-.
apply Cells;[|exact Lo9].
assert(88<=w2n YG)by(vm_compute;discriminate);lia.
*intros b0 len V;destruct(VLow b0 len V);apply Protect;lia.
- destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Sys Cut U P)as(b0&hq&world&base&bo0&item&At0&_&Hq&_&Name&Early&Work&Cache&_&_&Place&_).
pose proof(Yfo start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as<-.
rewrite(proj1(proj1 Cat))in Name;injection Name as<-.
unfold Yn in Hq;rewrite H in Hq;injection Hq as<-.
intros w it(L1& (_&L2) &_&_&L3)b0 len Sg High;exfalso.
destruct Cache as(N1& (_&N2) &_&_&N3).
rewrite N1 in L1;injection L1 as<-;unfold Yl in L2,N2;rewrite N2 in L2;injection L2 as E.
pose proof(Ya9 b hp hp it item(YaQ b hp it L3)(YaQ b hp item N3)(eq_sym E))as ->.
pose proof(Early b0 len Sg);lia.
Qed.
End QZp.
Module QCd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 QkK Qel Qq7 QJ Qae Qaa Qai Qab Qan QQ QG QN QT Qad Qln QuD QfQ Qxa.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz.
Import QbO Qa8 Qau QaT Qb2 Q2B QcA Qcy QBs QGi Q3i Qlu.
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
Import QeL QJ SiteTracker QG QQ QN QT Qai Qad Qae.
Import QZ Qan Qaa QbY Qc7 Qgn QaM Qab QXc.
Import QaZ QGi QaP.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qat Qau QeJ Qct QBs QDo Q3h QpL.
Import Qas QHR Qkf QbM Qbs Q2h QTy QnN Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q Q2T QcB Qj5 QZm Q4m QZd Q4n Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b QEm Q42 Q1N Q4C QVJ Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import QcD Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QZp Qum Qs9 QHn.
Import alist.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition loop_entry(start:S)bo arr pl rows n bs c raw stable rcs(u:S):=exists rdata rn rcap sdata sn scap,3<=rcap/\3<=scap/\YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs u.
Section Frame.
Variables(start:S) (bo arr pl rows n bs c raw stable rcs:word 64).
Hypothesis Order:w2n bs+80<=w2n bo.
Local Abbreviation I:=(loop_entry start bo arr pl rows n bs c raw stable rcs).
  Theorem YjLD(s t:S)hp top:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->YZn s t hp bs -> (forall k,List.In k(strlit "ws"::Yhh) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->I s ->I t.
Proof.
intros M H T Span D B Keep Keys(rdata&rn&rcap&sdata&sn&scap&RCap&SCap&Live&h&Lim&At&Rows&Rcs).
pose proof At as(Ptr&_);unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
exists rdata,rn,rcap,sdata,sn,scap;split;[exact RCap|split;[exact SCap|]].
pose proof(fun b len=>YjJ4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(_&Cat&SlotR&SlotS&FitR&FitS&Heads&Tail& (VLow&VRows&Index&W) &Cache).
set(V:=Yh6 raw rdata rcap stable sdata scap)in*.
destruct W as(dir&parts&records&zones&buf&floor&W&Protect).
pose proof W as(Dir&Views&Addr&Range&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
assert(Vr:V raw 24)by(left;auto).
assert(Vs:V stable 24)by(right;right;left;auto).
pose proof(VLow raw 24 Vr)as RawLow;pose proof(Fit raw 24 Vr)as RawTop.
assert(Names:forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k In;apply Keys;right;exact In).
assert(Kin:forall k,List.In k[strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;apply Names;unfold Yhh;cbn[List.In]in In|-*;tauto. }
pose proof(YeAK s t bo arr pl rows n bs c hp top M H T Span D B Keep Names Cat)as CatT.
pose proof Cat as(_& (idx&Jn) &Idx&_).
pose proof Jn as(ho&key&log0&hdr&tab0&_&_&_&_&_&_&_&BoArr&_).
pose proof(w2n_lt hp)as Small.
destruct Live as(h1&world&item&P1&Work&Wc&Place&Gap).
unfold Yn in P1;rewrite H in P1;injection P1 as<-.
assert(Live:YdS start s bs arr)by(exists hp,world,item;exact(conj H(conj Work(conj Wc(conj Place Gap))))).
pose proof(YihA start s t bs pl rows n bo arr c hp top Cat ltac:(lia)H T(proj1 Span)D B(Keys _(or_introl eq_refl))Keep Live)as LiveT.
pose proof(fun P Q=>Yevx s t bs pl rows n bo arr c hp P Cat H D B Keep Q)as RowStep.
assert(BlockLow:88<=w2n bs).
{ destruct(proj1 Block)as(b&len&R&Lo&Hi);pose proof(proj1(proj2(proj2(proj2 Dir)))b len R);lia. }
assert(BoField:forall off,off<=80 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w)by(intros off O;apply Keep;rewrite Yo by lia;lia).
assert(HeadKeep:forall l,V l 24 ->forall a,header_word l a ->memory t a=memory s a).
{ intros l In a(off&O& ->);pose proof(VLow l 24 In);pose proof(Fit l 24 In).
apply Keep;rewrite Yo by(destruct O as[->|[->| ->]];lia);destruct O as[->|[->| ->]];lia. }
assert(WLo:sourceBase<=w2n world).
{ pose proof(proj1 Work);assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(CacheT:Yb0 t top world item).
{ refine(YiZ s t hp top world item Wc(proj1 Span)(Keys _(or_introl eq_refl))D B _).
intros b len a Reg[L R];pose proof(YlI s hp world item WLo Wc b len Reg)as(F1&F2&F3).
apply Keep;[lia|lia|].
destruct Place as(lo&hi&_&tab&_&_&_&_&Eq&End&_).
pose proof Wc as(_& (_&Slot) &_&Room&_);unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia]. }
split;[exact LiveT|exists top;split;[lia|split;[|split;[exact(RowStep _ Rows)|unfold Yl;rewrite BoField by lia;exact Rcs]]]].
split;[exact T|split;[exact CatT|]].
split;[split;[rewrite D;exact(proj1 SlotR)|unfold Yl;rewrite BoField by lia;exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold Yl;rewrite BoField by lia;exact(proj2 SlotS)]|].
split;[exact(YjJ3 s t _ _ _ _ hp top(HeadKeep raw Vr)Span FitR)|].
split;[exact(YjJ3 s t _ _ _ _ hp top(HeadKeep stable Vs)Span FitS)|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact VLow|split;[exact(RowStep _ VRows)|split]].
+intros r Nm Ready.
destruct Idx as(h2&log1&buf0&items&r0&Old&_&_&_&_&_&_&_&_&Bounds&Nm0&_&_&Ready0&Apart&_).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
assert(ReadyT:YaD t top r0).
{ pose proof Ready0 as(Base&Wd&Wide&Content).
split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(Yf8 s t hp top _ _ _(table_lanes r0)_ Content(proj1 Span)Wd eq_refl D B _).
intros b len a Sg(L&U);pose proof(Ydo s hp r0 b len Ready0 Sg)as(Lo&Hi).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Sg)as Z.
unfold sourceBase in Base;unfold YU in Z;change(w2n(n2w 88:word 64))with 88 in Z;apply Keep;lia. }
assert(E:r=r0).
{ apply(Ya9 t top top r r0(YaQ t top r Ready)(YaQ t top r0 ReadyT)).
rewrite(Kin(Yag false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(Index r0 Nm0 Ready0).
+exists dir,parts,records,zones,buf,floor;split;[|exact Protect].
split;[|split;[|split;[exact Addr|split;[lia|split;[rewrite Kin by(cbn;tauto);exact Buf|auto]]]]].
*refine(Yp7 s t hp top dir parts parts records zones Dir M D B T(proj1 Span)(or_introl eq_refl) (Kin(strlit "bal_accounts")ltac:(cbn;tauto))_).
intros b len Pc a(L&U);pose proof(Yn1 s hp dir parts records zones Dir b len Pc)as(Lo&_&Hi).
pose proof(YCS s hp dir parts records zones bs 80(proj2(proj2(proj2(proj2(proj2 Dir))))) (proj1 Block)(proj1(proj2 Block))(proj2(proj2 Block))b len Pc)as Ap.
unfold YU in Ap;apply Keep;lia.
*exact(YeA8 s t hp top bs(proj1 Span)D B Keep ltac:(lia) (Kin(Yag false)ltac:(cbn;tauto))pl rows n bo arr parts records zones H Idx Views).
- intros w it(L1& (_&L2) &_&_&L3)b len Sg High p k In.
destruct CacheT as(N1& (_&N2) &_&_&N3).
rewrite N1 in L1;injection L1 as<-;unfold Yl in L2,N2;rewrite N2 in L2;injection L2 as E.
pose proof(Ya9 t top top it item(YaQ t top it L3)(YaQ t top item N3)(eq_sym E))as ->.
exact(Cache world item Wc b len Sg High p k In).
Qed.
Lemma entry_heap(s:S):I s ->exists hp,Yn s hp/\w2n hp<=w2n Yy/\w2n bs+80<=w2n hp/\88<=w2n bs/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs).
Proof.
intros(rdata&rn&rcap&sdata&sn&scap&_&_&_&hp&Lim&At&_).
pose proof(YjJ4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw 24 At ltac:(left;auto))as Fit.
destruct At as(H&Cat&_&_&_&_&_&_& (Low&_) &_).
pose proof(Low raw 24 ltac:(left;auto)).
pose proof Cat as((Bs&Pl&PlBs&_) &_).
exists hp;split;[exact H|split;[exact Lim|split;[lia|split;[lia|exact Bs]]]].
Qed.
Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YB QG.entry_call start lower.
Hypothesis Saved:YA QG.entry_call start lower.
  Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
  End Frame.
End QCd.
Module QcsU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB QoN Qq7 QJ Qae Qab QN QT Qln QuD QfQ Qdl Qxa QST.
Open Scope N_scope.
Import Qat.
Import Qiz.
Import Qa8 Qau QaT Qbh Qbl Q2B QcA QBs QGi Q3i.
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
Import QeL QJ SiteTracker QN QT Qae.
Import QbY Qc7 Qgn QaM Qab QXc.
Import QGi QaP.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qat Qau QBs QDo Q3h QpL.
Import QaC Qas QHR Qkf Qa0 QbM Qbs Q2h QTy QnN QaQ Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b QEm Q42 Q1N Q4C QVJ Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QHq QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QZp QCd QdJ.
Import alist.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation blocks:=(block_rows++[YaJ]).
  Lemma YjLE {F}(s:state 64 F)bs tx msg fence first(O E:word 64->N->Prop):YaW s bs tx msg fence first O -> (forall h old fresh warm,Yn s h ->List.Forall2(YaV s bs)blocks old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm -> (forall r,List.In r((old++fresh)++warm) ->YaD s h r) ->forall r,List.In r((old++fresh)++warm) ->Yav E r) -> (forall h b len,Yn s h ->E b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h) ->YaW s bs tx msg fence first(fun b len=>O b len \/E b len).
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&A1&A2&A3&A4&A5&B1&B2&Ro&Rf&Rw& (Items&Pairs) &Nd&Fit)Sep Size.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact Nd|]].
- intros r In;split;[exact(proj1(Items r In))|].
intros b len c k[X|X]Sg;[exact(proj2(Items r In)b len c k X Sg)|].
exact(Sep hp old fresh warm H Ro Rf Rw(fun q Q=>proj1(Items q Q))r In b len c k X Sg).
- intros b len[X|X];[exact(Fit b len X)|exact(Size hp b len H X)].
Qed.
Lemma YjLF {F}(s:state 64 F)bs tx msg fence first(O E:word 64->N->Prop):YaW s bs tx msg fence first O ->(forall b len,E b len ->O b len) ->YaW s bs tx msg fence first E.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&A1&A2&A3&A4&A5&B1&B2&Ro&Rf&Rw& (Items&Pairs) &Nd&Fit)Sub.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact Nd|]].
- intros r In;split;[exact(proj1(Items r In))|].
intros b len c k X Sg;exact(proj2(Items r In)b len c k(Sub b len X)Sg).
- intros b len X;exact(Fit b len(Sub b len X)).
Qed.
  Lemma YjLG {F}(s:state 64 F)bs tx msg fence first(O:word 64->N->Prop)b0 len0 b1 len1:YaW s bs tx msg fence first O ->O b0 len0 ->w2n b0<=w2n b1 ->w2n b1+len1<=w2n b0+len0 ->24<=len1 ->YaW s bs tx msg fence first(fun b len=>O b len \/(b=b1/\len=len1)).
Proof.
intros T Own Lo Hi Wide;pose proof T as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Ro&Rf&Rw& (Items&_) &_&Fit).
refine(YjLE s bs tx msg fence first O _ T _ _).
- intros h os fs ws Hh Bo Bf Bw Ready r In b len c k(-> & ->)Sg.
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
assert(E:forall base rows xs ys,List.Forall2(YaV s base)rows xs ->List.Forall2(YaV s base)rows ys -> (forall q,List.In q xs ->List.In q((os++fs)++ws)) ->(forall q,List.In q ys ->List.In q((old++fresh)++warm)) ->xs=ys).
{ intros base rows xs ys Bx By Ix Iy;refine(Yvu s hp hp base rows xs ys Bx By _ _);intros q Q;[exact(Ready q(Ix q Q))|exact(proj1(Items q(Iy q Q)))]. }
assert(os=old)by(refine(E _ _ _ _ Bo Ro _ _);intros q Q;apply List.in_or_app;left;apply List.in_or_app;now left).
assert(fs=fresh)by(refine(E _ _ _ _ Bf Rf _ _);intros q Q;apply List.in_or_app;left;apply List.in_or_app;now right).
assert(ws=warm)by(refine(E _ _ _ _ Bw Rw _ _);intros q Q;apply List.in_or_app;now right).
subst os fs ws;pose proof(proj2(Items r In)b0 len0 c k Own Sg)as Sep;unfold YU in*;lia.
- intros h b len Hh(-> & ->);unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
pose proof(Fit b0 len0 Own);lia.
Qed.
  Lemma YjLH {F}(s:state 64 F)bs tx msg fence first fence1 first1(O X:word 64->N->Prop)b1 len1:YaW s bs tx msg fence first O ->Y7 s bs tx msg fence1 first1 X ->X b1 len1 ->YaW s bs tx msg fence first(fun b len=>O b len \/(b=b1/\len=len1)).
Proof.
intros T(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Ro&Rf&Rw& (Items&_) &_&Fit)Own.
refine(YjLE s bs tx msg fence first O _ T _ _).
- intros h os fs ws Hh Bo Bf Bw Ready r In b len c k(-> & ->)Sg.
assert(E:forall base rows xs ys,List.Forall2(YaV s base)rows xs ->List.Forall2(YaV s base)rows ys -> (forall q,List.In q xs ->List.In q((os++fs)++ws)) ->(forall q,List.In q ys ->List.In q((old++fresh)++warm)) ->xs=ys).
{ intros base rows xs ys Bx By Ix Iy;refine(Ywq s h hp base rows xs ys Bx By _ _);intros q Q;[exact(YaQ s h q(Ready q(Ix q Q)))|exact(proj1(Items q(Iy q Q)))]. }
assert(os=old)by(refine(E _ _ _ _ Bo Ro _ _);intros q Q;apply List.in_or_app;left;apply List.in_or_app;now left).
assert(fs=fresh)by(refine(E _ _ _ _ Bf Rf _ _);intros q Q;apply List.in_or_app;left;apply List.in_or_app;now right).
assert(ws=warm)by(refine(E _ _ _ _ Bw Rw _ _);intros q Q;apply List.in_or_app;now right).
subst os fs ws;exact(proj2(Items r In)b1 len1 c k Own Sg).
- intros h b len Hh(-> & ->);unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;exact(Fit b1 len1 Own).
Qed.
  Lemma YjLI {F}(s:state 64 F)bs tx msg fence first(O V:word 64->N->Prop):YaW s bs tx msg fence first O ->YN6 s msg fence first ->Yb7 s tx ->YuN s bs(fun items=>forall r,List.In r items ->Yav V r) -> (forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx) ->YaW s bs tx msg fence first(fun b len=>O b len \/V b len).
Proof.
intros T(top&wm&Htop&_&_&_&_&_&Bm& (Wi&_) &_&Lo)After Rows Size.
pose proof T as(hp&_&_&_&H&_&_&_&A2&A3&A4&A5&_).
refine(YjLE s bs tx msg fence first O V T _ _).
- intros h os fs ws Hh Bo Bf Bw Ready r In b len c k Vb Sg.
destruct(Size b len Vb)as(_&_&End).
apply List.in_app_or in In as[In|In];[apply List.in_app_or in In as[In|In]|].
+refine(Rows h os Bo _ r In b len c k Vb Sg);intros q Q;apply Ready;apply List.in_or_app;left;apply List.in_or_app;now left.
+assert(Rd:YaD s h r)by(apply Ready;apply List.in_or_app;left;apply List.in_or_app;now right).
pose proof(Yt3 s h r Rd c k Sg)as Head.
assert(Row:exists spec,List.In spec tx_rows/\YaV s tx spec r).
{ clear -Bf In;induction Bf as[|x y xs ys Hd Tl IH];[contradiction|].
destruct In as[<-|In];[exists x;split;[now left|exact Hd]|destruct(IH In)as(z&Z1&Z2);exists z;split;[now right|exact Z2]]. }
destruct Row as(spec&Is& ((_&Cell) &_)).
pose proof(After spec(Yq r)Is Cell);unfold YU;lia.
+assert(ws=wm).
{ refine(Yvu s h top msg _ ws wm Bw Bm _ _);intros q Q;[apply Ready;apply List.in_or_app;now right|exact(proj1(Wi q Q))]. }
subst ws;assert(Rd:YaD s h r)by(apply Ready;apply List.in_or_app;now right).
pose proof(Yt3 s h r Rd c k Sg)as Head;pose proof(Lo r In);unfold YU;lia.
- intros h b len Hh Vb;destruct(Size b len Vb)as(S1&S2&S3).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;lia.
Qed.
End QcsU.
Module QcsV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaa Qab Qan QN QT Qad Qln QuD QfQ Qxa.
Open Scope N_scope.
Import Qat QZ.
Import Qiz.
Import QbO Qa8 Qau QbG QaT Qbh Qbl Q2B QcA QBs QGi Q3i.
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
Import QeL QJ SiteTracker QN QT Qad Qae.
Import QZ Qan Qaa QbY Qc7 Qgn QaM Qab QXc.
Import QaL QaZ QGi QaP.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qat Qau QBs QDo Q3h QpL.
Import Qas QHR Qkf QbM Qbs Q2h QTy Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b QEm Q42 Q1N Q4C QVJ Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u Qp9.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QcP QEA Qt9 QHL QbG QZp QCd QcsU QcA QdQ QIE QJb.
Import alist.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YjLJ(s:S)(bs bo raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64):=let V:=Yh6 raw rdata rcap stable sdata scap in exists hp,Yn s hp/\Yao s bo 40 raw/\Yao s bo 72 stable/\ YHK s raw rdata rn rcap hp/\YHK s stable sdata sn scap hp/\ YU raw 24 stable 24/\YU rdata(8*rcap)stable 24/\ (forall b len,V b len ->w2n bo+88<=w2n b) /\YuN s bs(fun items=>forall r,List.In r items ->Yav V r) /\ Yl s bo 32=Word rcs.
Lemma YjLK start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s:YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->YjLJ s bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros(_&hp&_& (H&_&SlotR&SlotS&FitR&FitS&Heads&Tail& (Low&Rows&_) &_) &_&Rcs).
exists hp;exact(conj H(conj SlotR(conj SlotS(conj FitR(conj FitS(conj Heads(conj Tail(conj Low(conj Rows Rcs))))))))).
Qed.
Lemma YjLL(s t:S)bs items:memaddrs t=memaddrs s ->w2n bs+80<dimword 64 -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n bs+80 ->memory t a=memory s a) ->List.Forall2(YaV s bs)(block_rows++[YaJ])items ->List.Forall2(YaV t bs)(block_rows++[YaJ])items.
Proof.
intros Dom Fit Keep Rows.
set(plan:=block_rows++[YaJ])in*.
assert(Slots:forall row,List.In row plan ->record_offset row<=48 \/record_offset row=72).
{ unfold plan;intros row H;cbn[block_rows YaJ List.app List.In]in H.
repeat destruct H as[<-|H];try(left;reflexivity);try(left;vm_compute;discriminate);try(right;reflexivity);contradiction. }
clearbody plan;induction Rows as[|spec r rest xs((D&Slot) &Width&Stride)Binding IH];[constructor|constructor].
- split;[|exact(conj Width Stride)].
split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Slot| |]].
all:specialize(Slots spec(or_introl eq_refl));rewrite Yo by lia;lia.
- apply IH;intros q In;apply Slots;now right.
Qed.
  Theorem YjLM(e t:S)bs pl rows n bo arr tx log buf(V:word 64->N->Prop)hp:YcK bs pl rows n bo arr tx log buf V e ->Yn e hp ->memaddrs t=memaddrs e ->be t=be e -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory e a) ->YuN t bs(fun items=>forall r,List.In r items ->Yav V r).
Proof.
intros(Group&_&Clear)H Dom Byte Keep.
destruct Group as(h&old&fresh&P&_&_&BsTx&TxHp&_&_&Bind&Tr&_&G&Bounds).
unfold Yn in H,P;rewrite H in P;injection P as<-.
pose proof(w2n_lt hp)as Small.
assert(Bs:88<=w2n bs)by exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))).
assert(BindT:=YjLL e t bs old Dom ltac:(lia)ltac:(intros a L U;apply Keep;lia)Bind).
assert(Gt:Yd6 t hp(YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh)).
{ apply(Yyc e t hp hp _ _ G(N.le_refl _)Dom Byte).
intros q b len a In Sg(Lo&Hi).
pose proof(Ydo e hp q b len(proj1(proj1 G q In))Sg)as(Lower&End).
pose proof(proj1(proj1(proj1 G q In)))as Min.
pose proof(proj2(proj1 G q In)bs 80 b len(or_introl(or_introl(conj eq_refl eq_refl)))Sg)as A1.
assert(Under:YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx(n2w 88)(w2n bs+80-88))by(left;do 5 right;split;reflexivity).
pose proof(proj2(proj1 G q In)_ _ b len Under Sg)as A2.
unfold YU in A1,A2;change(w2n(n2w 88:word 64))with 88 in A2;unfold sourceBase in Min;apply Keep;lia. }
intros top xs Slots Ready.
assert(E:xs=old).
{ exact(Yvu t top hp bs _ xs old Slots BindT Ready(fun q I=>proj1(proj1 Gt q(List.in_or_app old fresh q(or_introl I))))). }
subst xs;intros r In;exact(Clear hp old fresh H Bind Tr G r(List.in_or_app old fresh r(or_introl In))).
Qed.
Lemma YjLN(s t:S)hp top bs bo raw rdata rn rcap stable sdata sn scap rcs:let V:=Yh6 raw rdata rcap stable sdata scap in Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s -> (forall off,List.In off[32;40;72] ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) -> (forall a,header_word raw a \/header_word stable a ->memory t a=memory s a) ->YuN t bs(fun items=>forall r,List.In r items ->Yav V r) ->YjLJ s bs bo raw rdata rn rcap stable sdata sn scap rcs ->YjLJ t bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros V H T Span Dom Fields Words Rows(h&P&SlotR&SlotS&FitR&FitS&Heads&Tail&Low&_&Rcs).
unfold Yn in H,P;rewrite H in P;injection P as<-.
exists top;split;[exact T|].
split;[split;[rewrite Dom;exact(proj1 SlotR)|unfold Yl;rewrite Fields by(cbn;tauto);exact(proj2 SlotR)]|].
split;[split;[rewrite Dom;exact(proj1 SlotS)|unfold Yl;rewrite Fields by(cbn;tauto);exact(proj2 SlotS)]|].
split;[exact(YjJ3 s t _ _ _ _ hp top(fun a W=>Words a(or_introl W))Span FitR)|].
split;[exact(YjJ3 s t _ _ _ _ hp top(fun a W=>Words a(or_intror W))Span FitS)|].
split;[exact Heads|split;[exact Tail|split;[exact Low|split;[exact Rows|unfold Yl;rewrite Fields by(cbn;tauto);exact Rcs]]]].
Qed.
Lemma YjLO(l a hp:word 64)top:header_word l a ->w2n l+24<=top ->top<=w2n hp ->w2n l<=w2n a/\w2n a+8<=w2n l+24.
Proof. intros(off&O& ->)A B;pose proof(w2n_lt hp);rewrite Yo by(destruct O as[->|[->| ->]];lia);destruct O as[->|[->| ->]];lia. Qed.
  Theorem YjLP(start site e:S)lower bs pl rows n bo arr tx log buf raw rdata rn rcap stable sdata sn scap rcs:let V:=Yh6 raw rdata rcap stable sdata scap in Y03 start site e lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->YcK bs pl rows n bo arr tx log buf V e ->YjLJ e bs bo raw rdata rn rcap stable sdata sn scap rcs ->YjLJ site bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros V(pre&mid&_&_&_&_&_&_&Frame&Keep)Sp Bo L Held.
pose proof Held as(hp&H&_&_& (_&_&_&R1&R2&_) & (_&_&_&S1&S2&_) &_&_&Low&_).
destruct Frame as((eh&top&Eh&Top&Span) &_&Dom&Byte&_).
unfold Yn in Eh,H;rewrite H in Eh;injection Eh as<-.
pose proof(Low raw 24 ltac:(left;auto))as Lr;pose proof(Low stable 24 ltac:(right;right;left;auto))as Ls.
pose proof(w2n_lt hp)as Small.
refine(YjLN e site hp top bs bo raw rdata rn rcap stable sdata sn scap rcs H Top Span Dom _ _ _ Held).
- intros off In;apply(Keep hp _ H);cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia.
- intros a[W|W].
+pose proof(YjLO raw a hp(w2n hp)W ltac:(lia) (N.le_refl _));apply(Keep hp a H);lia.
+pose proof(YjLO stable a hp(w2n hp)W ltac:(lia) (N.le_refl _));apply(Keep hp a H);lia.
- exact(YjLM e site bs pl rows n bo arr tx log buf V hp L H Dom Byte(fun a A B=>Keep hp a H(N.le_trans _ _ _ Sp A)B)).
Qed.
End QcsV.
Module QcsW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QdB Qai QQ QG QN QJ Qae QcA QaT Qau Qas Qcq Qaa QZ Qab Qac QaP Qx8 QT.
Import Qsq Q7f QaM Qoy ProtectedGlobal Qak QEm.
Import QTB Q8j Q6V Qsi QS1 Qhj Qx5 Q0I.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 QT.
Import Qsq Q7f QaM Qoy ProtectedGlobal Qak QEm.
Import QTB Q8j Q6V Qsi QS1 Qhj Qx5.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Qp9.
Local Definition receipt_gap_region(bo arr b:word 64)(len:N):=b=bo/\len=Ydl bo arr.
Lemma receipt_gap_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf:Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n bo<=w2n arr ->YHM s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YcK bs pl rows n bo arr tx log buf(receipt_gap_region bo arr)s.
Proof.
intros Group Order Sep;split;[exact Group|split].
- destruct Group as(h&_&_&P&_&_&_&_&_&_&_&_&_&_&Bounds).
intros hp H b len[-> ->];unfold Yn in H,P;rewrite H in P;injection P as<-.
pose proof(Bounds bo 72 ltac:(left;right;right;right;left;left;right;left;auto)).
pose proof(Bounds arr 128 ltac:(left;right;right;right;left;left;right;right;auto)).
unfold Ydl;lia.
- intros h os fs H B T G item I b len c k[-> ->]Seg;exact(Sep h os fs B T G item I c k Seg).
Qed.
Lemma layout_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log buf:YcK bs pl rows n bo arr tx log buf(receipt_gap_region bo arr)s ->YHM s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros((hp&old&fresh&Ptr&_&_&_&_&_&_&B&T&_&G&_) &_&Apart)h os fs Bl Tr Group.
destruct(YqU s hp h bs tx _ _ old fresh os fs _ _ B T G Bl Tr Group)as(<- & <-).
intros item I c k Seg;exact(Apart hp old fresh Ptr B T G item I bo(Ydl bo arr)c k(conj eq_refl eq_refl)Seg).
Qed.
  Theorem YjLQ {F}(start first m alloc:state 64 F)lower bo arr rcs hp:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Ydn false)m ->caller_path mark YEf alloc(Ydn false)m ->lower<=clock m ->mapped first ->Yob start first bo arr ->FLOOKUP(globals m)(strlit "bo")=Some(ValWord bo) ->Yl m bo 24=Yl first bo 24 ->Yl first bo 32=Word rcs ->Yn m hp ->w2n bo+88<=w2n hp ->forall a,(w2n a<w2n bo+88 \/w2n rcs<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf(pub&count&txs&rcs' &Pub&Count&Fields&Lo&Sz&Hi)Bo Slot Rcs Heap Room.
destruct(ordinary_encoder_to_descriptors start m alloc lower M B U P At Cut Path)as(st&Tail&St&Ms&BoName&After).
destruct(proj2(proj2(proj2 Fields))24 txs(or_intror(or_intror(or_introl eq_refl))))as(_&Dom&W).
destruct(proj2(proj2(proj2 Fields))32 rcs' (or_intror(or_introl eq_refl)))as(_&_&W2).
rewrite Rcs in W2;injection W2 as<-.
destruct(After hp Heap)as(Older&_).
assert(DomS:memaddrs st(bo+n2w 24)%w)by(rewrite(proj2 Ms),<-(proj2 Mf);exact Dom).
assert(SlotS:Yl st bo 24=Word txs).
{ unfold Yl;rewrite Older;[exact(eq_trans Slot W)|rewrite Yo by(pose proof(w2n_lt arr);lia);lia]. }
change Yche with(Seq(Y1j false)(Seq(Y1j true)Yuf))in Tail.
destruct(YehI _ _ _ _ _ _ Tail eq_refl)as(mid&First&Rest).
destruct(YehI _ _ _ _ _ _ Rest eq_refl)as(v&Second&Last).
assert(Root:reached QG.entry_call start(Y1j false)st)by(eapply reached_child;[exact St|apply seq_left_run]).
destruct(YehQ false start st pub count M Pub Count Root)as(j&Index&J).
destruct(proj2(YeSK start st M B St))as(bytes&len&Enc).
assert(L:w2n(Ym7 txs(n2w j))=w2n txs+j*16)by(rewrite(proj1(Yzv txs j 8));apply Yo;pose proof(w2n_lt arr);lia).
assert(H:w2n(Ym7 txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))by(rewrite(proj2(Yzv txs j 8));apply Yo;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>Ym7 txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(Ychj st mid v bo txs j bytes len(eq_trans BoName Bo)DomS SlotS Index Ne Enc First Second)as(_&_&_&Keep).
assert(AtV:reached QG.entry_call start Yuf v).
{ eapply reached_child;[eapply reached_child;[exact St|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(Y9u _ _ _ _ _ Last chain_id_prefix_read_only(proj1 Mv))as Data.
intros a Region End;rewrite(f_equal fst Data:memory alloc=memory v).
etransitivity;[apply Keep;intro Eq;subst a;lia|exact(Older a End)].
Qed.
End QcsW.
Module QcsX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaa Qaw QaJ Qai Qab Qan QQ QG QN QT Qaf Qac Qad Qag Qay Qln QuD QfQ Qxa Qez Qat QZ Qcc.
Import Qiz.
Import Qa8 Qau QaT Q2B QBs QGi Q3i Qhj Qlu Qgi.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qah QeL QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qad Qae.
Import Qcb QZ Qan QgF Qag Qaa QbY Qak Qac Qc7 Qgn QaM Qab QXc.
Import Qgi.
Import QaZ QGi QaP Qkp.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qat Qau QBs QDo Q3h QpL.
Import Qas QHR Qkf QbM Qbs Q2h QTy QnN Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa7 Q3Q Qjx QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm Q42 Q1N Q4C QVJ Qdu QIg Q5u Qp9 Qbg Q5R Q4Z Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QZp QCd QcsU QIE QjO Qc4.
Import alist.
Import QpK QR3.
Import words alignment.
Import QIE QdB Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qat Qay Qas Qcq Qaa QZ Qab QU Qad Qac QcX QaP Qaw QT QaJ QUb.
Import Q7Z Q7f QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qhj Qkp Q8J QHm Qiz Qp9 Q0I Q55 Qlu Qc4 QbY Qcc Q8N QgF Qag Qez Qa7 QjO QcG3 Q7u.
Import extra.
Import Qb2y Q5r SiteTracker QbL Qcb.
Import QIm QXx Q8N Qag Qez Qa7 QRK QqP QU Qaw Qah QaJ QZ Qad Qab Qiz QaM Qcq Qas QG QN QT QJ Qaf QQ Qac QY Qae.
Import QHm Qak Qoy Qcc Qai QcFD QcFC QbY Qc4 QcEh QgF QaW Qbg QcG3 Qhj Qlu Q0I QUb.
Import QcsV QcsW QcGc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YjLR(s:S)bs pl rows n bo arr tx log buf(A V:word 64->N->Prop):YcK bs pl rows n bo arr tx log buf A s ->YcK bs pl rows n bo arr tx log buf V s ->YcK bs pl rows n bo arr tx log buf(fun b len=>A b len \/V b len)s.
Proof.
intros(G&B1&C1)(_&B2&C2);split;[exact G|split].
- intros hp H b len[O|O];[exact(B1 hp H b len O)|exact(B2 hp H b len O)].
- intros hp old fresh H Bl Tr Gr item I b len c k[O|O]Sg; [exact(C1 hp old fresh H Bl Tr Gr item I b len c k O Sg)|exact(C2 hp old fresh H Bl Tr Gr item I b len c k O Sg)].
Qed.
Lemma YjLS(s:S)bs pl rows n bo arr tx log buf(A V:word 64->N->Prop): (forall b len,V b len ->A b len) ->YcK bs pl rows n bo arr tx log buf A s ->YcK bs pl rows n bo arr tx log buf V s.
Proof.
intros Sub(G&B1&C1);split;[exact G|split].
- intros hp H b len O;exact(B1 hp H b len(Sub b len O)).
- intros hp old fresh H Bl Tr Gr item I b len c k O Sg;exact(C1 hp old fresh H Bl Tr Gr item I b len c k(Sub b len O)Sg).
Qed.
  Theorem YjLT(start pre m:S)lower bs pl rows n bo arr c tx log buf(V:word 64->N->Prop):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->YbT pre bo arr pl rows n bs c ->YuN pre bs(fun items=>forall r,List.In r items ->Yav V r) -> (forall hp b len,Yn pre hp ->V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn pre tx/\YcK bs pl rows n bo arr tx log buf V m.
Proof.
intros M B U P Cut At Run C Sep Room Group.
destruct(YeiR start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(_&Part).
pose proof Group as(h&os&fs&Hp&_&_&_&TxEnd&_&_&Bl&Tr&_&G&_).
destruct(Part tx log buf Group h os fs Bl Tr G)as(Old&_).
split;[exact Old|split;[exact Group|split]].
- intros hp H b bytes O;pose proof(Room tx b bytes Old O);unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;lia.
- intros hp old fresh H Bl' Tr' G' r I b bytes addr len O Seg.
destruct(Part tx log buf Group hp old fresh Bl' Tr' G')as(_&_&Bind&Ready&New).
apply in_app_or in I as[I|I].
+exact(Sep tx old Bind Ready r I b bytes addr len O Seg).
+unfold YU;pose proof(Room tx b bytes Old O);pose proof(New r I addr len Seg);lia.
Qed.
Lemma YjLU(s t:S)top bs bo raw rdata rn rcap stable sdata sn scap rcs:let V:=Yh6 raw rdata rcap stable sdata scap in Yn t top ->w2n top<=w2n Yy ->(forall b len,V b len ->w2n b+len<=w2n top) ->memaddrs t=memaddrs s -> (forall off,List.In off[32;40;72] ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) -> (forall a,header_word raw a \/header_word stable a ->memory t a=memory s a) ->YuN t bs(fun items=>forall r,List.In r items ->Yav V r) ->YjLJ s bs bo raw rdata rn rcap stable sdata sn scap rcs ->YjLJ t bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros V T Lim Fit Dom Fields Words Rows(h&P&SlotR&SlotS&FitR&FitS&Heads&Tail&Low&_&Rcs).
pose proof(Fit rdata(8*rcap)ltac:(right;left;auto))as Er;pose proof(Fit sdata(8*scap)ltac:(right;right;right;auto))as Es.
exists top;split;[exact T|].
split;[split;[rewrite Dom;exact(proj1 SlotR)|unfold Yl;rewrite Fields by(cbn;tauto);exact(proj2 SlotR)]|].
split;[split;[rewrite Dom;exact(proj1 SlotS)|unfold Yl;rewrite Fields by(cbn;tauto);exact(proj2 SlotS)]|].
split.
{ destruct FitR as((W1&W2&W3) &Pos&Sz&Hd&_);split;[|split;[exact Pos|split;[exact Sz|split;[exact Hd|split;[exact Er|exact Lim]]]]].
unfold Yfa,Yl in*;split;[|split];rewrite Words;try assumption;match goal with|-header_word raw(raw+n2w ?o)%w \/_=>left;exists o;auto end. }
split.
{ destruct FitS as((W1&W2&W3) &Pos&Sz&Hd&_);split;[|split;[exact Pos|split;[exact Sz|split;[exact Hd|split;[exact Es|exact Lim]]]]].
unfold Yfa,Yl in*;split;[|split];rewrite Words;try assumption;match goal with|-_ \/header_word stable(stable+n2w ?o)%w=>right;exists o;auto end. }
split;[exact Heads|split;[exact Tail|split;[exact Low|split;[exact Rows|unfold Yl;rewrite Fields by(cbn;tauto);exact Rcs]]]].
Qed.
  Theorem YjLV input ctxt s0 k first en m e lower bs pl rows n bo arr c raw rdata rn rcap stable sdata sn scap rcs:let V:=Yh6 raw rdata rcap stable sdata scap in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->Yob start first bo arr ->Yl first bo 32=Word rcs ->w2n rcs<=w2n raw ->w2n c+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr<=w2n stable ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+52<=w2n bo ->Ylu bo arr pl rows n bs(fun x=>x=c)en ->Yl en bo 24=Yl first bo 24 ->YpK en bs bo arr -> (exists u,Yn en u/\forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n u) ->YjLJ en bs bo raw rdata rn rcap stable sdata sn scap rcs ->exists tx log buf,Yn en tx/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ (forall b len,V b len ->w2n b+len<=w2n tx) /\ YcK bs pl rows n bo arr tx log buf V e/\ YjLJ e bs bo raw rdata rn rcap stable sdata sn scap rcs.
Proof.
intros V D start U P At Fresh Path Time Mf Output Rcs RawLo Low Sponge Bo Arr StLo Code CodeBo Inv Word Rows(u&Hu&Room)HeldEn.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
assert(RcsArr:w2n rcs<=w2n arr).
{ destruct Output as(pub&count&txs&rcs' &_&_&Fields&_&_&Hi).
destruct(proj2(proj2(proj2 Fields))32 rcs' (or_intror(or_introl eq_refl)))as(_&_&W2).
rewrite Rcs in W2;injection W2 as<-;lia. }
destruct(YUr start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yaf en(Ydn false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(YeiS start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y1B start en m false lower bo arr pl rows n bs c M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
pose proof HeldEn as(_&_&_&_&_&_&_&_&VLow&VRows&_).
destruct(YjLT start en m lower bs pl rows n bo arr c ts log buf V M B U P Te Site Fresh CatEn VRows ltac:(intros hp b len Hp O;unfold Yn in Hu,Hp;rewrite Hu in Hp;injection Hp as<-;exact(Room b len O))G)as(HenTs&Lv).
assert(u=ts)by(unfold Yn in Hu,HenTs;rewrite Hu in HenTs;now injection HenTs);subst u.
assert(Early:forall b len,V b len ->w2n b+len<=w2n ts)by(intros b len O;exact(proj2(proj2(Room b len O)))).
pose proof(YjLR m bs pl rows n bo arr ts log buf _ V(Yeko m bs pl rows n bo arr ts log buf G)Lv)as Lm0.
pose proof(Yhm3 m bs pl rows n bo arr ts log buf _ Lm0 Arr(Gap ts log buf G))as Lm.
destruct(Yw0(Yfv "price")Ye0 _ _ _ _ _ Path(ltac:(vm_compute;reflexivity):first_before(Yfv "price")Ye0(Ydn false)=Some Yf4))as(p&Head&Tail).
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
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Ob).
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact J).
pose proof(reached_trans _ _ _ _ _ _ Mid R)as Rp.
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&SiteOut).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
set(reg:=Ynx(Yhm2(fun b len=>YpM bs pl rows n bo arr ts log buf b len \/V b len)bo arr)key)in*.
pose proof(proj1(proj1(proj2 Inv c eq_refl)))as BsEn.
pose proof(proj2 Lm)as(Bounds&_).
assert(InV:forall b len,V b len ->reg b len)by(intros b len O;left;left;right;exact O).
assert(InO:reg bo(Ydl bo arr))by(left;right;split;reflexivity).
destruct(YhnM input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Ro SiteOut Tail Time BoP Jp Sponge Bo Arr Code Fl ltac:(lia)Low Size Fit Sender ltac:(intros b len[[[(_&O)|O]|(-> &_)]|(-> &_)];[exact O|pose proof(VLow b len O);lia|lia|lia])ltac:(intro Lo;left;left;left;split;[left;right;right;right;left;left;repeat(first[left;split;reflexivity|right])|exact Lo])Q L Qsmall Lsmall C Order(conj Sl Rt))as(Le&WordsE).
exists ts,log,buf.
pose proof Le as(Ge&BoundE&_).
pose proof Ge as(he&_&_&He&_&LimE&_&_&_&TsE&_).
split;[exact HenTs|split;[exact TsE|split;[exact Early|]]].
assert(Lve:YcK bs pl rows n bo arr ts log buf V e)by exact(YjLS e bs pl rows n bo arr ts log buf reg V InV Le).
split;[exact Lve|].
pose proof G as(hm&_&_&Hm&_&LimM&_&TsHm&_).
pose proof(proj1(proj2 Lalloc)key Heap)as BoundA.
pose proof(VLow raw 24 ltac:(left;auto))as Lr;pose proof(VLow stable 24 ltac:(right;right;left;auto))as Ls.
pose proof(Early raw 24 ltac:(left;auto))as Er;pose proof(Early stable 24 ltac:(right;right;left;auto))as Es.
pose proof(BoundA raw 24 ltac:(left;right;left;auto))as Ar;pose proof(BoundA stable 24 ltac:(left;right;right;right;left;auto))as As.
pose proof(w2n_lt ts)as Small.
assert(Held:YjLJ m bs bo raw rdata rn rcap stable sdata sn scap rcs).
{ destruct(Ytx start en m lower M B Site U P Te Fresh)as(top&Htop&_&_&_&_&FreshWords).
assert(top=ts)by(unfold Yn in Htop,HenTs;rewrite HenTs in Htop;now injection Htop);subst top.
assert(SpLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
refine(YjLU en m hm bs bo raw rdata rn rcap stable sdata sn scap rcs Hm LimM _ _ _ _ _ HeldEn).
- intros b len O;pose proof(Early b len O);lia.
- rewrite(proj2(path_mapped _ _ _ _ M Mid)),(proj2(path_mapped _ _ _ _ M At));reflexivity.
- intros off In.
assert(O:32<=off/\off+8<=88)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]];lia).
assert(E:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yo;lia).
apply FreshWords;lia.
- intros a[W|W].
+pose proof(YjLO raw a ts(w2n ts)W Er(N.le_refl _));apply FreshWords;lia.
+pose proof(YjLO stable a ts(w2n ts)W Es(N.le_refl _));apply FreshWords;lia.
- exact(YjLM m m bs pl rows n bo arr ts log buf V hm Lv Hm eq_refl eq_refl(fun a _ _=>eq_refl)). }
assert(BoM:FLOOKUP(globals m)(strlit "bo")=Some(ValWord bo))by(destruct Im as((? & ? & ? & ? &_&_&_&_& (O&_) &_) &_);exact O).
pose proof(YjLQ start first m alloc lower bo arr rcs hm M B U P Mid Hd ltac:(lia)Mf Output BoM(eq_trans Old Word)Rcs Hm ltac:(lia))as WordsA.
assert(Keep:forall b len a,reg b len ->YC b len a ->w2n bo<=w2n a ->w2n(YD bs)+52<=w2n a -> (w2n a<w2n bo+88 \/w2n rcs<=w2n a) ->w2n a+8<=w2n ts ->w2n a+8<=w2n key ->memory e a=memory m a).
{ intros b len a O A L1 L2 L3 L4 L5.
rewrite(WordsE b len a O A ltac:(lia) (or_introl L1)L2),(Recover a ltac:(lia)L5);exact(WordsA a L3 ltac:(lia)). }
refine(YjLU m e he bs bo raw rdata rn rcap stable sdata sn scap rcs He LimE(fun b len O=>proj2(proj2(BoundE he He b len(InV b len O))))_ _ _ _ Held).
- rewrite(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path)))), (proj2(path_mapped _ _ _ _ M Mid));reflexivity.
- intros off In.
assert(O:32<=off/\off+8<=88)by(cbn[List.In]in In;destruct In as[<-|[<-|[<-|[]]]];lia).
assert(E:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yo;lia).
apply(Keep bo _ _ InO);try(unfold YC,Ydl);lia.
- intros a[W|W].
+pose proof(YjLO raw a ts(w2n ts)W Er(N.le_refl _)).
apply(Keep raw 24 a(InV raw 24 ltac:(left;auto)));try(unfold YC);lia.
+pose proof(YjLO stable a ts(w2n ts)W Es(N.le_refl _)).
apply(Keep stable 24 a(InV stable 24 ltac:(right;right;left;auto)));try(unfold YC);lia.
- exact(YjLM e e bs pl rows n bo arr ts log buf V he Lve He eq_refl eq_refl(fun a _ _=>eq_refl)).
Qed.
End QcsX.
Module QcsY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QQ Qac QG QJ Qak.
Import lemmas.
Import QVe QHT QUQ QbY QaX QbP QaJ QaR QY.
Import extra.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import QbP QIS QG QP0 QaH Qak.
Import QVe QHT QUQ QA4 QbY QaV QaR QJk Qav QaW Qa5.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition paying(p:prog 64):bool:=match p with Call _ f _=>bool_decide(f=strlit "process_transaction")|_=>false end.
Local Definition block_loop_mark(p:prog 64):bool:=YaiA p&&negb(excludes_site paying(fun _=>true)p).
Local Example loop_entry_once:forallb(YaF block_loop_mark YZ7)(functions guestAst)=true/\ YeM(fun p=>negb(separated block_loop_mark YZ7 p))QG.entry_call=[] /\block_loop_mark(Seq Yet YfC)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition YjLW p:=negb(separated Ywh YyO p).
Local Definition YjLX f:=YyO f||bool_decide(f=strlit "process_transaction").
Local Example iteration_body_once:forallb(YaF Ywh YyO)(functions guestAst)=true/\ forallb(YaF YjLW YjLX)(functions guestAst)=true/\ excludes_site YjLW YjLX YdI=true/\Ywh Yaf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjLY {F}(iter s t:state 64 F):code iter=Yi ->reached YdI iter Yaf s ->reached YdI iter Yaf t ->s=t.
Proof.
intros C A B;destruct iteration_body_once as(Closed&Inv&Body&Mk).
assert(Safe:forall q u,reached YdI iter q u ->separated Ywh YyO q=true).
{ intros q u At;pose proof(YaU YjLW YjLX Inv YdI iter q u C Body At)as No.
unfold YjLW in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
exact(proj2(YdZJ Ywh YyO Closed YdI iter Yaf s(YVJ _ _ Closed YdI iter _ s C Safe A eq_refl)Mk C _ t(YVJ _ _ Closed YdI iter _ t C Safe B eq_refl)Mk)).
Qed.
Lemma YjLZ {F}(initial s t:state 64 F)i j:earlier_transactions initial s i ->earlier_transactions initial t j -> (i=j ->s=t) /\((i<j)%nat ->exists u,evaluate(YdI,dec_clock s)=(None,u) /\clock t<=clock u).
Proof.
intros A B;revert s i A;induction B as[z|z prior t j Past IH _ Run];intros s i A.
- split;[intros ->;now inversion A|intros L;inversion L].
- split.
+intros ->;inversion A as[|z0 p0 s0 j0 P0 G0 R0];subst.
assert(p0=prior)by exact(proj1(IH _ _ P0)eq_refl);subst;congruence.
+intros L;assert(C:i=j \/(i<j)%nat)by lia;destruct C as[->|C].
*assert(s=prior)by exact(proj1(IH _ _ A)eq_refl);subst;exists t;split;[exact Run|reflexivity].
*destruct(proj2(IH _ _ A)C)as(u&R&Le);exists u;split;[exact R|].
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(dec_clock prior))with(clock prior-1)in T;lia.
Qed.
  Theorem YjLa {F}(start en pre site:state 64 F):mapped start ->reached QG.entry_call start Yaf en ->reached QG.entry_call start Yaf pre ->reached Yaf en YcQ site ->reached Yaf pre YcQ site ->en=pre.
Proof.
intros M.
assert(One:forall x,reached QG.entry_call start Yaf x ->exists initial head j,reached QG.entry_call start(Seq Yet YfC)initial/\earlier_transactions initial head j/\ code(dec_clock head)=Yi/\reached YdI(dec_clock head)Yaf x/\0<clock head).
{ intros x At.
destruct(Ycp7 start x M At)as(u&U&Edge&_).
destruct(Ycp1 start u M U)as(iter&ls&rv&last&Iter&IU&_).
destruct(YkS _ _ _ _ _(proj1 transaction_loop_origins) (proj1 M)Iter eq_refl)as(head&Loop&Edge2).
inversion Edge2;subst.
destruct(Ycoz start head M Loop)as(initial&j&Init&Earlier).
exists initial,head,j;split;[exact Init|split;[exact Earlier|split;[exact(proj1(path_mapped _ _ _ _ M Iter))|split]]].
- exact(reached_trans _ _ _ _ _ _ IU(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
- lia. }
assert(No:forall x y,reached Yaf x YcQ site ->reached Yaf y YcQ site ->forall initial h k i j,earlier_transactions initial h i ->earlier_transactions initial k j ->reached YdI(dec_clock h)Yaf x ->reached YdI(dec_clock k)Yaf y ->0<clock k ->~(i<j)%nat).
{ intros x y X Y initial h k i j A B Ax By Pos L.
destruct(proj2(YjLZ _ _ _ _ _ A B)L)as(u&R&Le).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Ax X))as T1;rewrite R in T1;cbn[snd]in T1.
pose proof(evaluate_clock YcQ site _ _(surjective_pairing _))as T2.
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _ By Y))as T3;change(clock(dec_clock k))with(clock k-1)in T3;lia. }
intros A B X Y.
destruct(One en A)as(i1&h1&j1&I1&E1&C1&R1&P1).
destruct(One pre B)as(i2&h2&j2&I2&E2&C2&R2&P2).
destruct loop_entry_once as(Closed&Static&Mk).
assert(i1=i2)by exact(YdZK _ _ Closed QG.entry_call start _ i1 i2(proj1 M)Static Mk I1 I2);subst i2.
assert(j1=j2).
{ pose proof(No en pre X Y _ _ _ _ _ E1 E2 R1 R2 P2);pose proof(No pre en Y X _ _ _ _ _ E2 E1 R2 R1 P1);lia. }
subst j2;assert(h1=h2)by exact(proj1(YjLZ _ _ _ _ _ E1 E2)eq_refl);subst h2.
exact(YjLY _ _ _ C1 R1 R2).
Qed.
End QcsY.
Module QcsZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY Qc7 Qgn QaM Qab QXc.
Import QAL QUQ.
Local Example transaction_digit_check:Ydsf Ywh=true.
Proof. vm_compute;reflexivity. Qed.
End QcsZ.
Module Qcsa.
Import Qag.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdB Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Q53 Qx8 QWf Qeq Qaw Q6H QT QaJ Qaj.
Import Q7f QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp Qcx.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q9b Q0I QU6 Qcx Q8X Qbo.
Local Abbreviation price:= (Yfv "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks:first_before mark price(Ydn false)=Some YEf/\ spine_slot price(strlit "sender")sender_body=true/\ Ymw validation(before_mark price YefT)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qeq QlG QAL QUQ QcsZ Q53 QrY.
  Theorem YjLb input ctxt s0 k en m p lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->reached Yaf en(Ydn false)m ->lower<=clock p ->caller_path price Yf4 p(Ydn false)m ->exists alloc key,caller_path mark YEf alloc(Ydn false)m/\ Yn alloc key/\Ya p(strlit "sender")key/\ forall a,Ydk start a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P Root Seen Cut Path.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct admission_prefix_checks as(First&Slots&Read).
destruct(Yw0 mark price _ _ _ _ _ Path First)as(alloc&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_trans _ _ _ _ _ _ At A)as Ra.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YRu price Yf4 p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)as(pc&ls&rt&v&z&_&_&Edge&Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(Yekz _ _(path_mapped _ _ _ _ M Ra)Edge(fun hp=>YehG start alloc lower hp M Base U P Ra ltac:(lia)))as(key&hp&Hkey&Hptr&Sender&Al&Ah&Space&Mem&G).
pose proof(Yyx _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(YehI _ _ _ _ _ _ Body eq_refl)as(post&Run&End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start YefT post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(YfM _ _ _ _ _ End)as(last&Before&Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact YaeZ).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(Ygp _ Env _ Read _ _ _(proj1 Mp)Before)as Kept.
pose proof(reached_trans _ _ _ _ _ _ Post E)as Rp.
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold Ya;rewrite Slot;exact Sender|]]].
intros a(Sponge&_&_&Dig)EndA.
destruct(Ydsh start en Ywh Yaf M Base(YHh _ _ D)QcsZ.transaction_digit_check eq_refl Root)as(digits&Dw&Ws&_).
match type of Rb with reached _ _ _ ?s=>assert(Stable:forall q y,reached sender_body s q y ->FLOOKUP(globals y)Yib=Some(ValWord digits))end.
{ intros q y T.
rewrite(proj2(Yai _ _ workspace_table_checked Yaf en q y(YJ _ _(proj1 M)_ _ Root)eq_refl(reached_trans _ _ _ _ _ _ Seen(reached_trans _ _ _ _ _ _ A(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)T)))));exact Ws. }
destruct(YehB start _ post lower hp key a digits M Base U P Rb Run ltac:(pose proof(Yay _ _ _ _ E);lia)Sender Hptr ltac:(lia)Sponge EndA(Dig digits Dw)Stable)as(_&Same).
rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post),Same,Mem;reflexivity.
Qed.
End Qcsa.
Module Qcsb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaw QaJ Qai Qab QQ QG QN QT Qln QuD Qxa QZ.
Import Qiz.
Import Qa8 Qau QaT Q2B QBs Q3i Qlu.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QJ SiteTracker QG QQ QN QT QY Qaw Qai Qae.
Import QZ QbY Qak Qc7 Qgn QaM Qab QXc.
Import QaP Qkp.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm QVJ Qdu QIg Q5u Qp9 Q5R Q4Z Q3J QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA QZp QCd QcsU QjO Qc4.
Import alist.
Import QpK QR3.
Import words alignment.
Import QdB Qah Qai QQ QG QN QJ QY Qae QaT Qau Qas QZ Qab QaP Qaw QT QaJ.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9 Q0I Qpj Qlu Qc4 QbY QjO.
Import extra.
Import SiteTracker QbL.
Import QqP Qaw Qah QaJ QZ Qab Qiz QaM Qas QG QN QT QJ QQ QY Qae.
Import QHm Qak Qoy Qai QcFD QcFC Qpj QbY Qc4 Qlu Q0I.
Import QcsW QcsX QcsV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import Qcsa QrY.
Theorem YjLc input ctxt s0 k first en m p lower bs pl rows n bo arr c rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path(Yfv "price")Yf4 p(Ydn false)m ->lower<=clock p ->mapped first ->Yob start first bo arr ->Yl first bo 32=Word rcs ->w2n c+8<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->Ygx first bo arr pl rows n bs c en ->forall a,Ydk start a ->w2n a+8<=w2n bs ->memory p a=memory en a.
Proof.
intros D start U P At Fresh Path Time Mf Output Rcs Low Bo Arr(_&Inv&Word&Rows)a Spot Early.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
destruct(YUr start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yaf en(Ydn false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(YeiS start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y1B start en m false lower bo arr pl rows n bs c M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
destruct(YjLb input ctxt s0 k en m p lower D U P At Seen Time Path)as(alloc&key&Hd&Heap&Sender&Recover).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf c dir floor M B U P Mid Hd ltac:(lia)Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word)Gap)as(Ga&_).
pose proof Ga as(ha&_&_&Ha&_&_&BsTs&TsKey&_).
unfold Yn in Ha,Heap;rewrite Heap in Ha;injection Ha as<-.
pose proof G as(hm&_&_&Hm&_&LimM&_&TsHm&_).
assert(BoM:FLOOKUP(globals m)(strlit "bo")=Some(ValWord bo))by(destruct Im as((? & ? & ? & ? &_&_&_&_& (O&_) &_) &_);exact O).
pose proof(YjLQ start first m alloc lower bo arr rcs hm M B U P Mid Hd ltac:(lia)Mf Output BoM(eq_trans Old Word)Rcs Hm ltac:(lia))as WordsA.
rewrite(Recover a Spot ltac:(lia)),(WordsA a ltac:(lia)ltac:(lia)).
destruct(Ytx start en m lower M B Site U P Te Fresh)as(top&Htop&Ts&_&_&_&FreshWords).
pose proof G as(_&_&_&_&_&_&_&_&_&Ts0&_).
rewrite Ts in Ts0;injection Ts0 as<-.
pose proof(proj1 Spot)as Sp;change(2701132496<=w2n a)in Sp.
apply FreshWords;unfold sourceBase;lia.
Qed.
End Qcsb.
Module Qcsc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ QaJ Qai Qab QQ QG QN QT Qln QuD Qxa QZ.
Import Qiz.
Import Qa8 Qau QaT Q2B QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QJ SiteTracker QG QQ QN QT QY Qai.
Import QZ QbY Qak Qc7 Qgn QaM Qab QXc.
Import QaP Qkp.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm QVJ Qdu QIg Q5u Qp9 Q5R Q4Z Q3J QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA QZp QCd QcsU QJb Qa5 Qc4.
Import alist.
Import QpK QR3.
Import words alignment.
Import QdB Qah Qai QQ QG QN QJ QY QaT Qau Qas QZ Qab QcX QaP QT QaJ.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9 Qpj Qc4 QbY.
Import extra.
Import SiteTracker QbL.
Import QIm QRK QqP Qah QaJ QZ Qab Qiz QaM Qa5 Qas QG QN QT QJ QQ QY.
Import QHm Qak Qoy Qai Qpj QbY Qc4.
Import QcsX QcsY QcsV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QrT Qcsb QzM.
  Definition YjLd(start en site:S)lower pl bs:=forall mid p e,evaluate(Qc4.fresh_tx_call,en)=(None,mid) ->caller_path(Yfv "price")Yf4 p(Ydn false)mid ->caller_path Ye0 Yen e Yf4 p ->Y03 start site e(lower+1) ->Y02 start p e pl bs.
Theorem YjLe input ctxt s0 k lower first en site bo arr pl rows n bs c rcs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n c+8<=w2n bs ->w2n bs+80<=w2n bo ->mapped first ->Yob start first bo arr ->Yl first bo 32=Word rcs ->reached QG.entry_call start Yaf en ->Ygx first bo arr pl rows n bs c en ->reached Yaf en YcQ site ->YIl start site(lower+1)bs ->YjLd start en site lower pl bs ->Y02 start en site pl bs.
Proof.
intros D start U P Low Bo Mf Seed Rcs At Guard Hit(e&pl0&rows0&n0&bo0&arr0&tx&log&buf&Route&_&_&world&item&_&_&_&_&Layout)Bridge.
pose proof(proj1 Layout)as(h&_&_&Hp&_&_&BsTx&TxH&_).
pose proof Guard as(_& ((oh&sk&block&ref&_&_&_&Arr&_) &_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Route as(pre&mid&PreAt&Fresh&ToE&ToSite&Te&Heap&Frame&Keep).
assert(PreSite:reached Yaf pre YcQ site).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjLa start en pre site M At PreAt Hit PreSite)as<-.
destruct(Yw0(Yfv "price")Ye0 _ _ _ _ _ ToE(ltac:(vm_compute;reflexivity):first_before(Yfv "price")Ye0(Ydn false)=Some Yf4))as(p&Head&Tail).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
pose proof(YjLc input ctxt s0 k first en mid p lower bs pl rows n bo arr c rcs D U P At Fresh Head ltac:(lia)Mf Seed Rcs Low Bo ltac:(lia)Guard)as Pre.
intros b key a Rb K F Spot Pl Bs.
rewrite(Keep h a Hp(proj1 Spot)ltac:(lia)),(Bridge mid p e Fresh Head Tail Route b key a Rb K F Spot Pl Bs).
exact(Pre a Spot ltac:(lia)).
Qed.
End Qcsc.
Module Qcsd.
Import QrY QVb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qat Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qaw QT QaJ.
Import Q7Z Q7f QaM ProtectedGlobal Qak QEm.
Import Qkp Q8J QHm Qiz Qp9 Q8l Qbo Q7u QaV.
Import extra.
Import Q5r Qbc QaXf QdP SiteTracker QxR QeX Qh1 QbL Qcb.
Import Qb2z Qb2j QIm Qbs QbXr QaE Qdj QcEp Qb33 QRA Qs6 Qey QcV QVw Qb2y QbXR.
Local Abbreviation cut:= (before_mark Ye0 Yqg).
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YQt allowed cut=true/\ (keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\ FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(YrG balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->QJ.entry_call caller(edit_name balance)args body ls rt ->body=YrG balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem YjLf(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcK bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yil tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b \/Ydk start b) -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Yf4 price(YrG balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YrG balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YC b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->watch u ->watch v) -> (forall u v r,reached Yf4 price YsD u ->evaluate(YsD,u)=(Some(panSem.Return r),v) -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAD _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAa _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YYM start price lower bo M(Yac _ _ _ D)U P Rp ltac:(pose proof(Yay _ _ _ _ Site);pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)]. split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(Yil tx storage(Yj v));rewrite Fr;exact Eu. }
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yaa _ _ _ _ At)as R;pose proof(YeX cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y7j Ye0 Yqg s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Yf2 _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;destruct(FloorR b len O)as[Hhi|(Hsp&Hnib&_)]; [lia|split;[apply Hnib;exact(eq_trans(eq_sym(Ykt input ctxt s0 k out en1 _ D Out At1))Nib)|exact Hsp]])SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B; [exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YsD,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(Yekw bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)]. split;[exact Lz|split;[exact Cz|]];unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y1a _ s pair(proj1 Ms)YQt allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydrb;exact(Ycqw cut s pair p Sp).
Qed.
End Qcsd.
Module Qcse.
Import Qb33 QVb Qcb QrY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qat Qay Qas QZ Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT QaJ.
Import QRK QaM ProtectedGlobal Qak QEm.
Import Qkp Q8I Q8J QHm Qiz Q0I Q8l QU6 Q7u Q9J Qbw.
Import extra.
Import Qb2o Qb2y SiteTracker QbL Qcb.
Import Qb2z QIm Qb30 QxO.
Local Abbreviation mark:=(Yfv "acct").
Local Example shape_checks:first_before mark Ye0 YtI=Some second_account_site/\ arithmetic_prefix mark YtI=true/\spine_slot mark(strlit "sender")YtI=true/\ second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]Yqg.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb32 QVw Qdj.
Theorem YjLg input ctxt s0 k out p e lower key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YtI p ->caller_path Ye0 Yen e YtI p ->lower<=clock e ->Ya p(strlit "sender")key ->exists bound,reached YtI p Yqg bound/\ caller_path Ye0 Yen e Yqg bound/\ Ya bound(strlit "sender")key/\ forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b \/Ydk start b) ->query_owned regions key ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->YcK bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\ (forall b len a,regions b len ->YC b len a ->memory bound a=memory p a) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yil tx storage p ->Yil tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First&Pure&Slots&Shape).
destruct(Yw0 mark Ye0 _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y9u _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YRu Ye0 Yen e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]Yqg eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YFA input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;destruct(High b len I)as[Hhi|(Hsp&Hnib&_)]; [lia|split;[apply Hnib;exact(eq_trans(eq_sym(Ykt input ctxt s0 k out en _ D Out Here))Nib)|exact Hsp]])Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+intros storage Below Above Empty.
assert(Ee:Yil tx storage en).
{ change(Yil tx storage s);unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;destruct(High b len I)as[Hhi|(Hsp&Hnib&_)]; [lia|split;[apply Hnib;exact(eq_trans(eq_sym(Ykt input ctxt s0 k out en _ D Out Here))Nib)|exact Hsp]])Low Tx Key U P Ls Ce Q Name Run ltac:(lia)Below Above Ee).
Qed.
End Qcse.
Module Qcsf.
Import Qb2o QVb Qcb QrY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB Qe3 Qan Qah Qai QQ QG QN QJ QY QaT Qau Qat Qay Qas Qab QU Qac QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import panLang.
Import Qx8 Qbj QT.
Import QaM ProtectedGlobal Qak QEm.
Local Abbreviation mark:=(Yfv "sender").
Import Q8I Q8J QHm Qiz Q0I Q8l Q7u Q0H Qfn Q9J QSQ Qbw QjP QaV.
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Local Example Ye8N:Yekl=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example YelE:prefix_target(Yfv "acct")[strlit "sender"]check=Some Yekl/\ arithmetic_prefix(Yfv "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YjLh input ctxt s0 k out s t lower key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "sender")key ->exists next last,reached check s checked_account_tail next/\ evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ FLOOKUP(locals next)(strlit "sender")=FLOOKUP(locals s)(strlit "sender") /\ forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b \/Ydk start b) ->query_owned regions key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->YcK bs pl rows n bo arr tx log buf regions next/\ withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\ forall b len a,regions b len ->YC b len a ->memory next a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct YelE as(Prefix&Pure).
destruct(Yhc _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykp _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9u _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yekm input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite Ye8N in Sub,Seen.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[change(FLOOKUP(locals seen)(strlit "sender")=FLOOKUP(locals s)(strlit "sender"));exact(Slots _(or_introl eq_refl))|].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx KeyFit High Q Layout Scan.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;destruct(High b len I)as[Hhi|(Hsp&Hnib&_)]; [lia|split;[apply Hnib;exact(eq_trans(eq_sym(Ykt input ctxt s0 k out seen _ D Out(reached_trans _ _ _ _ _ _ Site Seen)))Nib)|exact Hsp]])Low Tx KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
split;[exact Lm|split;[exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)|]].
intros b len a I A;change(memory mid a=memory s a).
rewrite(Keep b len a I A);change(memory seen a=memory s a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
Qed.
End Qcsf.
Module Qcsg.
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
Import Qcsf QbCu QrY.
Theorem YjLi input ctxt s0 k out s t lower key rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ya s(strlit "sender")key ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,regions b len ->w2n bs<=w2n b \/Ydk start b) -> (w2n bs<=w2n(YD bs) ->regions(YD bs)64) ->query_owned regions key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->YcK bs pl rows n bo arr tx log buf regions t/\withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,regions b len ->YC b len a ->Ydk start a ->w2n a+8<=w2n(YD bs) ->memory t a=memory s a.
Proof.
intros D start U P Out Site Run Cut Sender SB Fl Low Buf Key Tx High Own Q L C.
destruct(YjLh input ctxt s0 k out s t lower key rv D U P Out Site Run Cut Sender)as(next&last&Visit&Rest&Exit&Name&Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf cell dir floor regions SB Fl Low Buf ltac:(lia)High Q L C)as(Ln&Cn&First).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as ToNext.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YC b len a ->Ydk start a ->w2n a+8<=w2n(YD bs) ->memory v a=memory next a).
assert(Kept:YcK bs pl rows n bo arr tx log buf regions last/\ withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell dir floor/\watch last).
{ apply(ordinary_admission_suffix_regions watch input ctxt s0 k out next last rv bs pl rows n bo arr tx log buf cell dir floor regions D Out ToNext Fl Low Buf Key Tx Own).
- intros u v Eq W b len a O A Lo Hi;rewrite Eq;exact(W b len a O A Lo Hi).
- intros u v r R Mu Lu W Exec Words b len a O A Lo Hi.
rewrite(Words b len a O A(or_introl Hi));exact(W b len a O A Lo Hi).
- intros u v r R Exec Lu Keep W b len a O A Lo Hi.
rewrite(YfJj input ctxt s0 k u v a r D(proj2(proj2(proj2 Lo))) (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ ToNext R))Exec a(N.le_refl _)).
exact(W b len a O A Lo Hi).
- exact Rest.
- exact(conj Ln(conj Cn(fun _ _ _ _ _ _ _=>eq_refl))). }
destruct Kept as(Lt&Ct&Words).
split;[change(YcK bs pl rows n bo arr tx log buf regions(Yj t));rewrite Exit;exact Lt|split].
- exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Ct).
- intros b len a I A Lo Hi;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Words b len a I A Lo Hi)(First b len a I A)).
Qed.
End Qcsg.
Module Qcsh.
Import QrY Qcsd Qcse Qcsg QbCu.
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
Import Qcb Qkp Qe3 QU Qaw QIm Qan Qah QaJ QaM QQ QIE Qb30 QcEx Q55 QUb QVw QJC Qai QJ Qab QY Qat QbXr QG Qay Qak.
Open Scope N_scope.
Import QN.
Local Opaque evaluate Yi guestAst.
Theorem YjLj input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage(reg:word 64->N->Prop):let small:=Ynx(YpM bs pl rows n bo arr ts log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 p ->caller_path Ye0 Yen e Yf4 p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n bs<=w2n log ->w2n bs<=w2n(YD bs) ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n ts ->w2n c+8<=w2n bs ->w2n buf+64<=w2n ts ->w2n bs+80<=w2n key ->Ya p(strlit "sender")key -> (forall b len,reg b len ->w2n bs<=w2n b \/Ydk start b) -> (w2n bs<=w2n(YD bs) ->reg(YD bs)64) ->query_owned reg key ->YcK bs pl rows n bo arr ts log buf reg p ->query_owned small key ->YcK bs pl rows n bo arr ts log buf small p ->withdrawal_scan_catalog p bs pl rows n bo arr ts log buf c dir floor ->w2n ts+72<=w2n storage ->Yil ts storage p ->YcK bs pl rows n bo arr ts log buf reg e/\ forall b len a,reg b len ->YC b len a ->Ydk start a ->w2n a+8<=w2n bs ->memory e a=memory p a.
Proof.
intros small D start U P Out Site Path Cut Bo J LogLow KeyLow SB Bs Arr Code Fl Ts Low Buf Fit Sender High Own Q L Qs Ls C Order Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yelf input ctxt s0 k out p e lower D Out Site Path Cut)as(bound&en&z&rv&Edge&Tail&Visit&Run&Time&InFrame&OutFrame&Name&BoundName).
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Name;exact Sender).
assert(Le:YcK bs pl rows n bo arr ts log buf reg en)by(change(YcK bs pl rows n bo arr ts log buf reg(Yj en));rewrite InFrame;exact L).
assert(Lse:YcK bs pl rows n bo arr ts log buf small en)by(change(YcK bs pl rows n bo arr ts log buf small(Yj en));rewrite InFrame;exact Ls).
pose proof(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ InFrame C)as Ce.
destruct(YjLi input ctxt s0 k out en z lower key rv bs pl rows n bo arr ts log buf c dir floor reg D U P Out Visit Run Time Se SB ltac:(lia)Low Buf Code Ts High Own Q Le Ce)as(Lz&Cz&CheckWords).
assert(Ee:Yil ts storage en)by(change(Yil ts storage(Yj en));rewrite InFrame;exact Empty).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr ts log buf c dir floor key storage rv D U P Out Visit Run Time SB ltac:(lia)Code Fl Ts Buf Low Fit Qs Se Lse Ce Order Ee)as(_&_&Ez).
assert(Lb:YcK bs pl rows n bo arr ts log buf reg bound)by(change(YcK bs pl rows n bo arr ts log buf reg(Yj bound));rewrite OutFrame;exact Lz).
assert(Eb:Yil ts storage bound)by(change(Yil ts storage(Yj bound));rewrite OutFrame;exact Ez).
pose proof(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ OutFrame Cz)as Cb.
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
assert(Sb:Ya bound(strlit "sender")key)by(unfold Ya;rewrite BoundName;exact Sender).
destruct(YjLg input ctxt s0 k out bound e lower key D U P Out Rb Tail Cut Sb)as(q&Seen&End&Sq&Second).
destruct(Second bs pl rows n bo arr ts log buf c dir floor reg SB ltac:(lia)Low Buf ltac:(lia)High Q Lb Cb)as(Lq&Cq&LookupWords&Saved).
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root Yf4 p)Edge)Seen)as Rq.
destruct(YYM start p lower bo M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(sk&log0&_&_&Names).
destruct(Names _ _(reached_root Yf4 p))as(J0&_);rewrite J in J0;injection J0 as<-.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,reg b len ->YC b len a ->Ydk start a ->w2n a+8<=w2n bs ->memory v a=memory q a).
destruct(YjLf watch input ctxt s0 k out p q e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Out Site Rq End Cut Bo(proj1(Names _ _ Rq))SB ltac:(lia)Arr Fl Ts Low Buf ltac:(lia)Fit Q Sq Order High ltac:(intros u v Eq W b len a R A Lo Outside;rewrite Eq;exact(W _ _ _ R A Lo Outside))ltac:(intros balance u v r R Jv Name0 Live RunE TimeE Journal Keep W b len a Reg A Lo Outside;rewrite(Keep _ _ a Reg A ltac:(lia));exact(W _ _ _ Reg A Lo Outside))ltac:(intros u v r R RunE Keep W b len a Reg A Lo Outside;rewrite(YfJj input ctxt s0 k u v a r D(proj2(proj2(proj2 Lo))) (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site R))RunE a(N.le_refl _));exact(W _ _ _ Reg A Lo Outside)) (conj Lq(conj Cq(Saved storage ltac:(lia)Order Eb)))ltac:(intros ? ? ? ? ? ? ?;reflexivity))as((LeNd&_&_) &EditWords).
split;[exact LeNd|].
intros b len a R A Lo Outside.
rewrite(EditWords _ _ a R A Lo Outside),(LookupWords _ _ a R A).
change(memory(Yj bound)a=memory p a);rewrite OutFrame;change(memory z a=memory p a).
rewrite(CheckWords _ _ a R A Lo ltac:(lia));exact(f_equal(fun st=>memory st a)InFrame).
Qed.
End Qcsh.
Module Qcsi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaw QaJ Qai Qab Qan QQ QG QN QT Qaf Qag Qby Qay Qln QuD Qxa Qez Qat.
Import Qiz.
Import Qa8 Qau QaT Q2B QBs Q3i Qlu.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qah QeL QJ SiteTracker QG QQ QN QT QY Qaw Qai Qae.
Import Qcb Qan QgF Qag QbY Qak Qc7 Qgn QaM Qab QXc.
Import QaP Qkp.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qat Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy QnN Q4R ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa7 Q3Q Qjx QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm QVJ Qdu QIg Q5u Qp9 Qbg Q5R Q4Z Q3J QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA QZp QCd QcsU QIE Qc4.
Import alist.
Import QpK QR3.
Import words alignment.
Import QIE QJC QdB Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qat Qay Qas Qcq Qab QaP Qaw QT QaJ QUb.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9 Q55 Qpj Qlu Qc4 QbY Q8N QgF Qag Qez Qa7.
Import extra.
Import SiteTracker QbL Qcb.
Import Q8N Qag Qez Qa7 QqP Qaw Qah QaJ Qab Qiz QaM Qcq Qas QG QN QT QJ Qaf QQ QY Qae.
Import QHm Qak Qoy Qai QcFD QcFC Qpj QbY Qc4 QcEh QgF QaW Qbg Qlu QUb.
Import QcsX QcsV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import Qcsc Qcsh.
Lemma YjLk(s:S)bs pl rows n bo arr tx log buf(a:word 64):88<=w2n a ->w2n a+24<=w2n bs ->Ya3 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YcK bs pl rows n bo arr tx log buf(fun b len=>b=a/\len=24)s.
Proof.
intros Low End Active;split;[exact Active|split].
- destruct Active as(h&_&_&H&_&_&BT&Th&_).
intros hp P b len(-> & ->);unfold Yn in H,P;rewrite H in P;injection P as<-;lia.
- intros hp old fresh P Bl Tr G q I b len c k(-> & ->)Seg.
pose proof(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k ltac:(left;right;right;right;right;right;split;reflexivity)Seg)as Away.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in*;lia.
Qed.
Theorem YjLl input ctxt s0 k first en site lower bs pl rows n bo arr c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->mapped first ->Yob start first bo arr ->w2n c+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n arr+128 ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->Ygx first bo arr pl rows n bs c en ->YjLd start en site lower pl bs.
Proof.
intros D start U P At Mf Output Low Sponge Bo Arr KeyLo Code Sk(_&Inv&Word&Rows)m p e Fresh Head Tail Route.
pose proof Route as(_&_&_&_&_&_&Time&_).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Head));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
destruct(YUr start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yaf en(Ydn false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(YeiS start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y1B start en m false lower bo arr pl rows n bs c M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf c dir floor D U P Mid ltac:(lia)Head Mf Output Im Fl Buf Size G Cat Sponge Bo(eq_trans Old Word)Gap Site Fresh)as(key&storage&Sender&Fit&Qsmall&Lsmall&C&Sl&Rt&Order).
pose proof CatEn as(_& (idx&hh&sk0&log0&owner&tab&_&Sk0&J0&_&_&JLo&_) &_).
rewrite Sk in Sk0;injection Sk0 as<-;rewrite J in J0;injection J0 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ At)as CodeAt.
pose proof Inv as((oh&sk&block&ref&_&_&_&_& (Ob&_) &_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Ob).
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact J).
pose proof(reached_trans _ _ _ _ _ _ Mid R)as Rp.
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&SiteOut).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
intros be name a Reach Nm Addr Spot Pl Bs.
set(small:=Ynx(YpM bs pl rows n bo arr ts log buf)key).
set(reg:=fun b len=>small b len \/ (b=a/\len=24)).
pose proof(proj1 Spot)as Sp;change(2701132496<=w2n a)in Sp.
pose proof(YjLR p bs pl rows n bo arr ts log buf _ _ Lsmall(YjLk p bs pl rows n bo arr ts log buf a ltac:(lia)Bs(proj1 Lsmall)))as L.
assert(Q:query_owned reg key).
{ split;[exact(proj1 Qsmall)|]. intros v W;destruct(proj2 Qsmall v W)as(b&len&O&In).
exists b,len;exact(conj(or_introl O)In). }
destruct(YjLj input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Ro SiteOut Tail ltac:(lia)BoP Jp ltac:(lia)ltac:(lia)Sponge Bo Arr Code Fl ltac:(lia)Low Size Fit Sender ltac:(intros b len[[(_&O)|(-> &_)]|(-> &_)];[now left|left;lia|now right])ltac:(intro Lo;left;left;split;[left;right;right;right;left;left;repeat(first[left;split;reflexivity|right])|exact Lo])Q L Qsmall Lsmall C Order(conj Sl Rt))as(_&WordsE).
exact(WordsE a 24 a(or_intror(conj eq_refl eq_refl))ltac:(unfold YC;lia)Spot ltac:(lia)).
Qed.
End Qcsi.
Module Qcsj.
Import Qcrr Qau.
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
Import QT QQ QbM Qai QJ QbX QnN QaQ QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 QnN QccK Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1A QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QaM.
Import QcrX QaQ QlP.
Import QcrY Qer.
Import Q6D QTt Q5f QcjG QC9 QsN Q2F.
  Definition YZi(start caller:S)bs pl rows n bo arr tx log buf msg fence first(P:word 64->N->Prop) (Inner:table_instance->Prop):=exists O ws item be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,Ya6 start ws/\ YqI O ws item bs pl rows n bo arr tx log buf fence first/\ YPT O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller/\ Yoj O ws item bs pl rows n bo arr tx log buf msg fence first caller/\ Yud bs tx msg item/\ (forall b len,Yhz bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx) /\ forall b len,P b len \/YIe Inner b len ->forall a,YC b len a ->outside(Yhz bo rcs j raw rd stb sd rc sc)a.
Section Receipt.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yj cut=Yj u.
Theorem YjLm(sys:S)bs pl rows n bo arr tx log buf msg fence first v prev Inner hp0 registry oldRegions private owns:YixV sys bs arr buf v prev Inner hp0 registry oldRegions private ->Yn sys tx ->YZi start caller bs pl rows n bo arr tx log buf msg fence first private Inner ->Y7 caller bs tx msg fence first(Yze sys bs tx arr owns) ->payment_packet start caller bs pl rows n bo arr tx log buf msg fence first/\ Y7 u bs tx msg fence first(Yze sys bs tx arr owns) /\ Ycd private caller u/\Ycd(YIe Inner)caller u.
Proof.
intros(_&_& (last&dir&origin&base&records&zones&X&Saved& -> &Clear) &_&_&Installed&_)Ptr(O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out&del&World&Layout&Storage&P&Gaps&Older&Outside)Group.
split.
{ exists O,ws,item,be0,rcs,skey,fee,j,raw,rd,stb,sd,rn,rc,sn,sc,out,del.
exact(conj World(conj Layout(conj Storage(conj P(conj Gaps Older))))). }
pose proof(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame)as Extra.
destruct(Extra _ Group)as((_&Next&_) &Keep).
split;[exact Next|].
destruct Layout as((Lo&_) &Key&_&_&Log&_).
specialize(Clear tx Ptr).
pose proof(proj1 Clear)as Span.
destruct(Extra _(YitJ sys caller bs tx arr _ msg fence first owns ltac:(lia)ltac:(lia)Clear Group))as(_&Words).
split.
- intros b len a Part W.
pose proof(Span b len(or_introl Part))as(L&_).
apply Words;split;[exists b,len;split;[now left|split;[lia|split;[lia|exact W]]]|exact(Outside b len(or_introl Part)a W)].
- intros b len a(q&I&Seg)W.
destruct(Installed q I)as((Bounds&_) &Good).
pose proof(proj1(Bounds b len Seg))as L.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;lia. }
apply Keep;split.
+exists b,len;split;[right;exists q;exact(conj(Good tx Limit)Seg)|].
split;[lia|split;[lia|exact W]].
+exact(Outside b len(or_intror(ex_intro _ q(conj I Seg)))a W).
Qed.
End Receipt.
End Qcsj.
Module QF1.
Import Q6D Qcs2 QaT Qcry Qcs1 QkD Qa5 QUi Qcmm Qcin QLa Qcml Qcmn QnI Qms Qak QC9 QT2 Qcmo QQ QNr QM7 Qu8 QcnN QcnO QL1 QsN Qc0 QtQ QXH QMg QlP.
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
Import QaC Qb2 Qas Qfy QT QbU QDA QnO Qai QJ Qab QqU Qsg QQX QBv QRR Qvu QBA Qlt QN Qau QG Qxk QAN QbV QFU QIS QJk QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QY QdB QaQ QFr QWd QUZ QYs QaT QYQ.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUU QO2 Qtu Qsg QY QaQ.
Import QIw QTt Q5f Qcik QlP QC9 QtQ QsN Q2F.
Import QPM Qcsj Qcoh Qab QEX.
Definition YjLn(start sys caller b:S)bs pl rows n bo arr:=forall buf v prev(Inner:table_instance->Prop)hp0 registry oldRegions private,YjIa sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->exists tx log cell dir floor packet stop msg fence first initialX,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n arr+128<=floor/\ YbG b msg/\ YZi start caller bs pl rows n bo arr tx log buf msg fence first private Inner/\ Ycd(Yixa sys dir)sys b/\ 96<=w2n stop-w2n packet/\ YpN(w2n packet+96)caller caller bs pl rows n bo arr tx log buf msg fence first/\ YwT sys sys caller bs tx arr/\ Y9I sys caller packet/\ (forall p,FLOOKUP(globals sys)(Yag true)=Some(ValWord p) ->YRf sys b p) /\ named_storage_index_covered b initialX/\ Ydg b bs tx buf arr msg owns initialX/\ YdZ b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYU(YBx private)initialX hp0 hp packet/\ Ylw registry oldRegions records zones/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix) /\ w2n msg+176<=w2n packet/\ Y7 caller bs tx msg fence first(Yze sys bs tx arr owns) /\ account_snapshot sys b bs tx/\ FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Theorem YjLo input ctxt s0 k lower(sys caller cut u:S)bs pl rows n bo arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yd4 caller ->reached Yd4 caller Yba u ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->Yj cut=Yj u ->YjLn start sys caller u bs pl rows n bo arr ->YjIh start sys caller u bs pl rows n bo arr.
Proof.
intros D start M Base Root At Reach U P Run Time Frame Work buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&initialX&ArrFloor&Warm&Data&DirKeep&Size&Iter&Kept&OldMotion&Header&Index&Workspace&Input&FitPacket&Protected&Snap&WSName&LogName).
pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Y7z start sys u tx M Base Root(reached_trans _ _ _ _ _ _ At Reach)Ts)as Ptr.
destruct(YjLm input ctxt s0 k lower caller cut D M Base(reached_trans _ _ _ _ _ _ Root At)U P Run Time u Frame sys bs pl rows n bo arr tx log buf msg fence first v prev Inner hp0 registry oldRegions private _(proj1 Archive)Ptr Data Protected)as(Packet&Next&PV&QV).
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,initialX.
do 18(split;[assumption|]);exact LogName.
Qed.
End QF1.
Module Qcsk.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import QbO Qcw Qkp QBs QZ QT Qag QU Qbe Qb12 Qb14 Qb1J Q8c Qan Qaa QcV Qc7 QaJ QdO Qcr QaL QaM QQ Qy5 QbB QJ Qce Qa5 QY QN Qae Qak Qiz Qvo Qb2A QHq Qad QlD Qb3J QcN Qfk QaA QaK Qau Qab Qgm Qa8 QjC Qdj Qat Qd4 QoL Qbi Qarx QnO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition linked_companion {F}(s:state 64 F)(lo tab:word 64)size lanes:=exists hp r,Yn s hp/\Yq r=tab/\Yau r=size/\table_lanes r=lanes/\ YaR s hp r/\Yav(YtM lo tab)r.
Section InsertLinked.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,YcM kv size a ->YC lo(w2n tab-w2n lo)a.
Hypothesis State:YP8 u lo tab size stride.
Hypothesis Comp:linked_companion u lo tab size lanes.
Theorem table_insert_linked:linked_companion t lo tab size lanes.
Proof.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Comp as(hp&r&H&At&Bt&Lt&Tr&Ap).
destruct State as(hp' &a&H' &Al&Lim&Contents&_).
assert(Eh:hp'=hp)by(unfold Yn in H,H';rewrite H in H';injection H' as ->;reflexivity);subst hp'.
assert(Owns:forall b len,YtM lo tab b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len(-> & ->).
pose proof(YhM u hp tab size stride a Contents Base Str8)as Segs.
pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia. }
assert(Te:YaR e hp r)by(apply(YiL u e hp r);[reflexivity|exact Tr]).
assert(He:Yn e hp)by exact H.
assert(G:Ydd e hp(YtM lo tab)[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,YcM kv(Yau r)cell ->exists b n,YnU(YtM lo tab)[]b n/\YC b n cell).
{ intros cell Q;rewrite Bt in Q;exists lo,(w2n tab-w2n lo);split;[left;split;reflexivity|exact(Cover cell Q)]. }
assert(Ft:w2n kv+Yau r<=dimword 64)by(rewrite Bt;exact Fit).
assert(Tt:Ya e(strlit "t")(Yq r))by(rewrite At;exact Ht).
destruct(YemP e z hp(YtM lo tab)r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Ft He Al Lim Me Tt Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&_).
exists stop,(YdP r new);split;[exact Hz|split;[exact At|split;[exact Bt|split;[exact Lt|split]]]].
- apply(YiL z _ stop _);[reflexivity|exact Tz].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
Qed.
End InsertLinked.
Lemma companion_frame {F}(s t:state 64 F)lo tab size lanes:Yj t=Yj s ->linked_companion s lo tab size lanes ->linked_companion t lo tab size lanes.
Proof.
intros E(hp&r&H&A&B&L&T&Ap);exists hp,r.
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[unfold Yn;rewrite G;exact H|split;[exact A|split;[exact B|split;[exact L|split;[exact(YiL s t hp r E T)|exact Ap]]]]].
Qed.
  Section PrecompilesL.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->YcM(base+n2w(j*20))%w 20 a ->YC lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.
End PrecompilesL.
Section WarmLoopL.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:Ylj size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
  Definition warm_frameL(s:state 64 F):= (forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\ (forall a,YC lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0/\ FLOOKUP(globals s)YEB=FLOOKUP(globals s0)YEB.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frameL s ->Ya s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frameL s ->Ya s i(n2w j) ->j<bound ->exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64/\ forall a,YcM kv size a ->YC lo(w2n tab-w2n lo)a.
Lemma warm_body_stepL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<bound ->warm_frameL s ->YP8 s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(warm_body x i key,s)=(None,t) ->Ya t i(n2w(j+1)) /\warm_frameL t/\YP8 t lo tab size stride/\linked_companion t lo tab size lanes/\Yeie lo tab s t.
Proof.
intros M Ax J Fr Ts Lc I Run;rewrite evaluate_eqn in Run;cbn[warm_body evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s))as[[r|]u]eqn:Insert in Run;[discriminate|].
destruct(Key s j Fr I J)as(kv&Ek&Fit&Cov).
destruct(Yeid s u x key lo tab kv size stride lanes M Insert Ax Ek Base Width Str Str8 Lo88 Gap Fit Cov Ts)as(Tu&Keep&Grow&Loc&Dom&Byte&Code&Keys).
pose proof(table_insert_linked s u x key lo tab kv size stride lanes M Insert Ax Ek Base Str8 Lo88 Gap Fit Cov Ts Lc)as Lu.
assert(Iu:Ya u i(n2w j))by(unfold Ya;rewrite Loc;exact I).
pose proof(Yap _ _ protected_precompiles(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)(proj1 M)eq_refl _ _ Insert)as Pk.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybg u i _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaT|split;[split;[|split;[|split]]|split;[exact Tu|split;[(apply(companion_frame u);[reflexivity|exact Lu])|]]]].
- intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|rewrite Loc;exact(proj1 Fr y Ny)].
- intros a C;cbn[set_var set_locals memory];rewrite(Keep a C);exact(proj1(proj2 Fr)a C).
- cbn[set_var set_locals memaddrs];rewrite Dom;exact(proj1(proj2(proj2 Fr))).
- cbn[set_var set_locals globals];rewrite Pk;exact(proj2(proj2(proj2 Fr))).
- split;[exact Keep|split;[exact Grow|split;[exact Dom|split;[exact Byte|split;[exact Code|exact Keys]]]]].
Qed.
Theorem warm_loop_stateL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<=bound ->warm_frameL s ->YP8 s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(While g(warm_body x i key),s)=(None,t) ->Ya t x tab/\warm_frameL t/\YP8 t lo tab size stride/\linked_companion t lo tab size lanes/\Yeie lo tab s t.
Proof.
remember(bound-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Ax Range Fr Ts Lc I Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:Gd in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as<-;split;[exact Ax|split;[exact Fr|split;[exact Ts|split;[exact Lc|]]]].
split;[intros;reflexivity|split;[pose proof Ts as(hp&_&H&_);exists hp,hp;split;[exact H|split;[exact H|lia]]|split;[reflexivity|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]]]. }
assert(J:j<bound).
{ apply(Guard s j w Fr I Range Gd);intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(warm_body x i key,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfF _ Bytes(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(warm_body_stepL(dec_clock s)u j M Ax J Fr Ts(companion_frame s(dec_clock s)_ _ _ _ eq_refl Lc)I Step)as(Iu&Fu&Tu&Lu&Eff).
assert(Au:Ya u x tab)by(unfold Ya;rewrite(proj1 Fu x Xi);rewrite<-(proj1 Fr x Xi);exact Ax).
destruct(IH(bound-(j+1))ltac:(lia)(j+1)u eq_refl(YI _ _ _ _ Step M)Au ltac:(lia)Fu Tu Lu Iu Run)as(At&Ft&Tt&Lt&Eff2).
split;[exact At|split;[exact Ft|split;[exact Tt|split;[exact Lt|exact(Yeif lo tab s u t Eff Eff2)]]]].
Qed.
End WarmLoopL.
  Lemma companion_of_empty {F}(s:state 64 F)lo tab size lanes:sourceBase<=w2n tab ->Ylj size ->8<=8*lanes ->YP8 s lo tab size(8*lanes) ->Yep s tab ->linked_companion s lo tab size lanes.
Proof.
intros Base Wid Str8(hp&a&H&Al&Lim&Contents&Out)Root.
exists hp,(Build_table_instance tab size lanes a);split;[exact H|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
- split;[split;[exact Base|split;[exact Wid|split;[exact Str8|exact(YKU s hp tab size(8*lanes)a Contents)]]]|left;exact Root].
- intros b n c k(-> & ->)Seg.
unfold YV,YIm,Ytf in Seg;cbn[Yq table_stride table_arrays_at table_lanes]in Seg.
destruct Out as(O1&O2&O3&O4).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
  Local Abbreviation lo:=(n2w 88:word 64).
Theorem level2_walkL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s1 tab stop site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->Ylu bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) ->YyF s1 tab stop 20 24 ->w2n h0<=w2n tab ->aligned 3 tab=true ->mapped s1 ->be s1=be m ->frozen bo arr pl rows n bs cells m h0 s1 -> (exists kv,FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) -> (exists base,FLOOKUP(globals s1)YEB=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) -> (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall a,YC lo(w2n tab-w2n lo)a ->memory s a=memory s1 a) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) -> (forall s3,YP8 s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 -> (forall y,y<>strlit "i" ->FLOOKUP(locals s3)y=FLOOKUP(locals s1)y) -> (forall a,YC lo(w2n tab-w2n lo)a ->memory s3 a=memory s1 a) ->memaddrs s3=memaddrs s1 ->reached root st0 Yeil s3 ->caller_path YnP YcQ site Yeil s3 ->result) ->reached root st0 YMm s1 ->caller_path YnP YcQ site YMm s1 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp La Created Tlo At M1 B1 P1(kv&Ls&Kl&Kh)(base&Bp&Bl&Bh)(nalv&Ln&Nb&KA)L3 Q R.
pose proof(Yein m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Lo88:88<=w2n lo)by(vm_compute;discriminate).
assert(Wlo:w2n lo=88)by reflexivity.
assert(Gap:w2n lo+24<=w2n tab)by(rewrite Wlo;change(w2n YG)with 2701132496 in G80;lia).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo<=w2n a)by(intros c a Hc Rd;rewrite Wlo;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(Xi:strlit "aa"<>strlit "i")by discriminate.
pose proof(w2n_lt tab)as Tt.
rewrite aa_cont_shape in R,Q.
  destruct(YwC _ _ _ _ _ _ _ _ Q R eq_refl)as(x0&E0&R0&Q0);apply skip_run in E0;subst x0.
  destruct(YwC _ _ _ _ _ _ _ _ Q0 R0 eq_refl)as(x1&E1&R1&Q1).
destruct(Yeid s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap ltac:(lia)(Y0d lo tab kv 20 Yeiq At Kl Kh) (created_state s1 lo tab stop 20 24 Created Gap))as(T1&Keep1&Grow1&Loc1&Dom1&Byte1&Code1&Keys1).
assert(Cm0:linked_companion s1 lo tab 20 3).
{ apply(companion_of_empty s1 lo tab 20 3 Base ltac:(left;left;reflexivity)ltac:(lia)(created_state s1 lo tab stop 20 24 Created Gap)).
destruct Created as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt. }
pose proof(table_insert_linked s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base ltac:(lia)Lo88 Gap ltac:(lia)(Y0d lo tab kv 20 Yeiq At Kl Kh)(created_state s1 lo tab stop 20 24 Created Gap)Cm0)as Cm1.
pose proof(YI _ _ _ _ E1 M1)as Mx1.
assert(Eff1:Yeie lo tab s1 x1)by exact(conj Keep1(conj Grow1(conj Dom1(conj Byte1(conj Code1 Keys1))))).
pose proof(Yeip m h0 bo arr pl rows n bs cells lo tab s1 x1 H0 Im Sp88 Tlo P1 M1 B1 Eff1 Mx1 ltac:(destruct T1 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px1.
assert(Bx1:be x1=be m)by(rewrite Byte1;exact B1).
pose proof(Yap _ _ protected_precompiles(Yeii,s1)(proj1 M1)eq_refl _ _ E1)as Pk1.
  destruct(YwC _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2&E2&R2&Q2);apply skip_run in E2;subst x2.
  destruct(YwC _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3&E3&R3&Q3).
destruct(YcZ _ _ _ _ E3)as(v3&Ev3& ->);cbn[eval]in Ev3;injection Ev3 as<-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in*.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite Yhf by discriminate;rewrite Loc1;exact La).
  destruct(YwC _ _ _ _ _ _ _ _ Q3 R3 eq_refl)as(x4&E4&R4&Q4).
rewrite warm_loop_body in E4.
assert(Ptr3:FLOOKUP(globals x3)YEB=Some(ValWord base))by(unfold x3;cbn[set_var set_locals globals];rewrite Pk1;exact Bp).
assert(Mx3:mapped x3)by exact Mx1.
assert(Px3:frozen bo arr pl rows n bs cells m h0 x3)by(apply(frozen_same bo arr pl rows n bs cells m h0 x1 x3);[reflexivity|exact Px1]).
assert(I3:Ya x3(strlit "i")(n2w 0))by(apply YaT).
assert(Cm3:linked_companion x3 lo tab 20 3)by(apply(companion_frame x1);[reflexivity|exact Cm1]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")YbdM YbdP lo tab 20 24 3 18 x3 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x3)(t:=x4)(j:=0)as(L4a&Fr4&T4&Cm4&Eff4).
- intros s j w _ I J Gd Nz;cbn[YbdP eval]in Gd;unfold YvK in Gd;unfold Ya in I;rewrite I in Gd;cbn[asm.word_cmp ValWord]in Gd;rewrite Yeim in Gd by lia;destruct(N.ltb_spec j 18);[lia|injection Gd as<-;contradiction].
- intros s j(_&_&_&Ps)I J;exists(base+n2w(j*20))%w.
assert(W:w2n(base+n2w(j*20))%w=w2n base+j*20)by(rewrite Yo by lia;reflexivity).
split;[cbn[YbdM eval extra.OPT_MMAP];unfold YvK;rewrite Ps,Ptr3;unfold Ya in I;rewrite I;change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[lia|apply Y0d;[exact Yeiq|exact At|lia|lia]].
- exact Mx3.
- exact L3a.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact T1.
- exact Cm3.
- exact I3.
- exact E4.
- pose proof(YI _ _ _ _ E4 Mx3)as Mx4.
pose proof(Yeip m h0 bo arr pl rows n bs cells lo tab x3 x4 H0 Im Sp88 Tlo Px3 Mx3 Bx1 Eff4 Mx4 ltac:(destruct T4 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px4.
destruct Eff4 as(Keep4&Grow4&Dom4&Byte4&Code4&Keys4).
destruct Fr4 as(Loc4&Mem4&Adr4&_).
  destruct(YwC _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5&E5&R5&Q5).
destruct(YcZ _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in*.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
  assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite Yhf by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;rewrite Yhf by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,YC lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
  destruct(YwC _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold Yeik in E6.
assert(Cm5:linked_companion x5 lo tab 20 3)by(apply(companion_frame x4);[reflexivity|exact Cm4]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")address_key Yeij lo tab 20 24 3(w2n nalv+1)x5 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj2 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(L6a&Fr6&T6&Cm6&Eff6).
+intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:Ya s(strlit "nal")nalv)by(unfold Ya;rewrite Fl by discriminate;exact Lna).
assert(Ge:eval s Yeij=Some(ValWord(if word_lt(n2w j)(nalv+n2w 1)%w then n2w 1 else n2w 0))).
{ apply Yeio;[cbn[eval];exact I|exact(Ybg s(strlit "nal")nalv(n2w 1)Ns)]. }
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nalv)in Ge;rewrite word_add_n2w,Yeim in Ge by lia.
destruct(N.ltb_spec j(w2n nalv+1));[exact H|contradiction].
+intros s j(Fl&Fm&Fa&_)I J.
destruct(KA s j ltac:(intros y Ny;rewrite(Fl y Ny);exact(Lc5 y Ny))ltac:(intros a C;rewrite(Fm a C);exact(Mc5 a C))ltac:(rewrite Fa;exact Ad5)I J)as(kv' &Ek&K1&K2).
exists kv';split;[exact Ek|split;[lia|apply Y0d;[exact Yeiq|exact At|lia|lia]]].
+exact Mx5.
+exact L5a.
+lia.
+split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
+exact T4.
+exact Cm5.
+apply YaT.
+exact E6.
+pose proof(YI _ _ _ _ E6 Mx5)as Mx6.
pose proof(Yeip m h0 bo arr pl rows n bs cells lo tab x5 x6 H0 Im Sp88 Tlo Px5 Mx5 Bx5 Eff6 Mx6 ltac:(destruct T6 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px6.
destruct Eff6 as(Keep6&Grow6&Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
destruct(YwC _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
apply(L3 x6 T6 Cm6 Mx6 ltac:(rewrite Byte6;exact Bx5)Px6);[| |exact(eq_trans Adr6 Ad5)|exact Q7|exact R7].
*intros y Ny;rewrite(Loc6 y Ny);exact(Lc5 y Ny).
*intros a C;rewrite(Mem6 a C);exact(Mc5 a C).
Qed.
  Lemma truncate_row_mono {F}(s:state 64 F)hp hq r:YaR s hp r ->w2n hp<=w2n hq ->YaR s hq r.
Proof.
intros((Base&Width&Wide&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yma s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma companion_grow {F}(s t:state 64 F)lo tab size lanes(hs B ht:word 64):linked_companion s lo tab size lanes ->Yn s hs ->w2n hs<=w2n B ->Yn t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->(forall c:word 64,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->linked_companion t lo tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs HB Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yn in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(YeU s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
destruct T as((Base&_&Wide&Rep) &_).
destruct(YcI s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&_&Hi).
apply Keep;lia.
Qed.
  Theorem level3_table_keysL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s3 tab site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->Ylu bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->YP8 s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 -> (exists akv nk,FLOOKUP(locals s3)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals s3)(strlit "nkeys")=Some(ValWord nk) /\ w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n tab) -> (forall s5 tab_ak,linked_companion s5 lo tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->YP8 s5(n2w 88)tab_ak 52 56 ->YBQ s5 lo tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->aligned 3 tab_ak=true -> (exists hp,Yn s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yy) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) -> (forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals s5)y=FLOOKUP(locals s3)y) -> (forall c,88<=w2n c ->w2n c+8<=w2n tab_ak ->memory s5 c=memory s3 c) ->memaddrs s5=memaddrs s3 ->reached root st0 YOq s5 ->caller_path YnP YcQ site YOq s5 ->result) ->reached root st0 Yeil s3 ->caller_path YnP YcQ site Yeil s3 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp Tlo T3 CmA3 M3 B3 P3(akv&nk&Lak&Lnk&Nb&A88&Aend)L4 Q R.
pose proof(Yein m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
pose proof T3 as(hk&a3&Hk&Alk&Limk&Ct3&_).
pose proof(YhM s3 hk tab 20 24 a3 Ct3 Base ltac:(lia)tab 88 ltac:(left;split;reflexivity))as(_&_&Tk).
assert(Basek:sourceBase<=w2n hk)by lia.
pose proof(Yeiu s3 lo tab 20 24 hk T3 Base ltac:(lia)Hk)as Ti3.
pose proof(YEX bo arr pl rows n bs cells m h0 s3 M3 B3 P3)as Cs.
rewrite ak_node_shape in R,Q.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&_);cbn[YHS extra.OPT_MMAP eval]in Args;injection Args as<-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 M3),Fn in Look';destruct(_&&_)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>destruct(Y4F ent mid hk 52 56 8 _ M3 Hk Basek Limk Alk ltac:(vm_compute;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> &stop&Created)end.
assert(Af:Yede(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(Yee0 s3 mid _ _ _ _ _ _ hk Af M3 Enter Ev Hk Limk)as(Grow&Low&Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(YI _ _ _ _ Ev(M3:mapped(set_locals _(dec_clock s3))))as Mmid.
assert(Pmid:frozen bo arr pl rows n bs cells m h0 mid).
{ apply YJf;apply(Yedy bo arr pl rows n bs cells m h0 Im H0 s3 mid hk Cs Hk);[exact Mmid|rewrite Byte;exact B3|exact Grow|exact Low|exact Keys]. }
pose proof Created as(Hs&Als& (Rg1&Rg2) &_).
assert(Timid:YBQ mid lo tab 20 24 hk).
{ apply(Yeiv s3 mid lo tab 20 24 3 hk Ti3 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom Byte).
- intros hs Hs';unfold Yn in Hs',Hk;rewrite Hk in Hs';injection Hs' as<-;exists stop;split;[exact Hs|split;[exact Als|lia]].
- intros c _ C;exact(Low c C). }
assert(Qc:reached root st0 Yeis(set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid)))by(eapply reached_child;[exact Q|eapply continuation_run;eassumption]).
set(s4:=set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid))in*.
rewrite ak_cont_shape in Path,Qc.
  destruct(YwC _ _ _ _ _ _ _ _ Qc Path eq_refl)as(x5&E5&R5&Q5).
destruct(YcZ _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))s4)in*.
assert(Mx5:mapped x5)by exact Mmid.
assert(Bx5:be x5=be m)by(unfold x5,s4;cbn[set_var set_locals be];rewrite Byte;exact B3).
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 mid x5);[reflexivity|exact Pmid]).
assert(Lk5:FLOOKUP(locals x5)(strlit "ak")=Some(ValWord hk)).
{ unfold x5;rewrite Yhf by discriminate;unfold s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]. }
assert(Lc5:forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals x5)y=FLOOKUP(locals s3)y).
{ intros y Ni Na;unfold x5;rewrite Yhf by(intros E;exact(Ni(eq_sym E)));unfold s4;rewrite Yhf by(intros E;exact(Na(eq_sym E)));reflexivity. }
assert(Ti5:YBQ x5 lo tab 20 24 hk)by exact Timid.
assert(Ck5:YyF x5 hk stop 52 56)by exact Created.
assert(Lakx:FLOOKUP(locals x5)(strlit "al_keys")=Some(ValWord akv))by(rewrite Lc5 by discriminate;exact Lak).
assert(Lnkx:FLOOKUP(locals x5)(strlit "nkeys")=Some(ValWord nk))by(rewrite Lc5 by discriminate;exact Lnk).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
  destruct(YwC _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold key_loop in E6.
destruct(warm_loop_stateL(strlit "ak")(strlit "i")key_entry Yeit(n2w 88)hk 52 56 7(w2n nk)x5 ltac:(discriminate)Basek ltac:(left;right;left;reflexivity)eq_refl ltac:(lia)ltac:(rewrite W88;lia)ltac:(rewrite W88;lia)key_body_bytes ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(Lk6&Fr6&T6&CmK6&Eff6).
- intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:eval s(Var Local(strlit "nkeys"))=Some(ValWord nk))by(cbn[eval];rewrite Fl by discriminate;exact Lnkx).
pose proof(Yeio s(Var Local(strlit "i"))(Var Local(strlit "nkeys"))(n2w j)nk I Ns)as Ge.
change(eval s Yeit=Some(ValWord(if word_lt(n2w j)nk then n2w 1 else n2w 0)))in Ge.
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nk)in Ge;rewrite Yeim in Ge by lia.
destruct(N.ltb_spec j(w2n nk));[exact H|contradiction].
- intros s j(Fl&_&_&_)I J;exists(akv+n2w(j*52))%w.
assert(As:FLOOKUP(locals s)(strlit "al_keys")=Some(ValWord akv))by(rewrite Fl by discriminate;exact Lakx).
assert(W:w2n(akv+n2w(j*52))%w=w2n akv+j*52)by(rewrite Yo by(pose proof(w2n_lt tab);lia);reflexivity).
split;[cbn[key_entry eval extra.OPT_MMAP];rewrite As;unfold Ya in I;rewrite I;change(Some(ValWord(akv+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(akv+n2w(j*52))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[pose proof(w2n_lt tab);lia|apply Y0d;[exact Yeiq|exact Alk|rewrite W88;lia|lia]].
- exact Mx5.
- exact Lk5.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia)).
- apply(companion_of_empty x5(n2w 88)hk 52 7 Basek ltac:(left;right;left;reflexivity)ltac:(lia)(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia))).
destruct Ck5 as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt.
- apply YaT.
- exact E6.
- pose proof(YI _ _ _ _ E6 Mx5)as Mx6.
pose proof T6 as(h6&a6&H6&Al6&Lim6&Ct6&_).
pose proof(YhM x6 h6 hk 52 56 a6 Ct6 Basek ltac:(lia)hk 88 ltac:(left;split;reflexivity))as(_&_&Hk6).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n(n2w 88:word 64)<=w2n a)by(intros c a Hc Rd;rewrite W88;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
pose proof(Yeip m h0 bo arr pl rows n bs cells(n2w 88)hk x5 x6 H0 Im Sp88 ltac:(lia)Px5 Mx5 Bx5 Eff6 Mx6 ltac:(exists h6;split;[exact H6|exact Lim6]))as Px6.
destruct Eff6 as(Keep6& (g5&g6&G5&G6&Gle) &Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
assert(Ti6:YBQ x6 lo tab 20 24 hk).
{ apply(Yeiv x5 x6 lo tab 20 24 3 hk Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom6 Byte6).
- intros hs Hs';unfold Yn in Hs',G5,G6,H6;rewrite G5 in Hs';injection Hs' as<-;rewrite G6 in H6;injection H6 as<-.
exists g6;split;[exact G6|split;[exact Al6|lia]].
- intros c C1 C2;apply Keep6;unfold YC;rewrite W88;lia. }
destruct(YwC _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
assert(MemA:forall c,88<=w2n c ->w2n c+8<=w2n hk ->memory x6 c=memory s3 c).
{ intros c C1 C2;rewrite(Mem6 c ltac:(unfold YC;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2). }
assert(CmA6:linked_companion x6 lo tab 20 3).
{ apply(companion_grow s3 x6 lo tab 20 3 hk hk h6 CmA3 Hk(N.le_refl _)H6 ltac:(lia)); [rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|rewrite Byte6;unfold x5,s4;cbn[set_var set_locals be];exact Byte|exact MemA]. }
apply(L4 x6 hk CmA6 CmK6 T6 Ti6 ltac:(lia)Alk ltac:(exists h6;split;[exact H6|split;[exact Al6|lia]])Mx6 ltac:(rewrite Byte6;exact Bx5)Px6 Lk6); [| |rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|exact Q7|exact R7].
+intros y Ni Na;rewrite(Loc6 y Ni);exact(Lc5 y Ni Na).
+intros c C1 C2;rewrite(Mem6 c ltac:(unfold YC;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2).
Qed.
  Lemma companion_keep_above {F}(s t:state 64 F)tab size lanes(hs ht:word 64):linked_companion s(n2w 88)tab size lanes ->Yn s hs ->Yn t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s -> (forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n hs ->memory t c=memory s c) ->linked_companion t(n2w 88)tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yn in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(YeU s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
pose proof T as((Base&_&Wide&Rep) &_).
destruct(YcI s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&L24&Hi).
pose proof(Ap(n2w 88)(w2n tab-w2n(n2w 88:word 64))b len(conj eq_refl eq_refl)Seg)as Sa.
unfold YU in Sa;change(w2n(n2w 88:word 64))with 88 in Sa.
pose proof Base as Bs;rewrite A in Bs;change(2701131776<=w2n tab)in Bs.
apply Keep;lia.
Qed.
  Lemma insert_call_linked {F}(u t:state 64 F)x key tab kv hp r(owns:word 64->N->Prop):mapped u ->evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t) ->FLOOKUP(locals u)x=Some(ValWord tab) ->eval u key=Some(ValWord kv) ->Yn u hp ->aligned 3 hp=true ->w2n hp<=w2n Yy ->YaR u hp r ->Yq r=tab ->Yav owns r -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcM kv(Yau r)cell ->exists b n,owns b n/\YC b n cell) ->w2n kv+Yau r<=dimword 64 ->exists stop new,Yn t stop/\w2n hp<=w2n stop/\YaR t stop(YdP r new) /\Yav owns(YdP r new) /\ forall b n a,owns b n ->YC b n a ->memory t a=memory u a.
Proof.
intros Mu Run Lx Ek H Al Lim Tr At Ap Owns Cover Fit.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")(Yq r))by(rewrite At;unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Te:YaR e hp r)by(apply(YiL u e hp r);[reflexivity|exact Tr]).
assert(He:Yn e hp)by exact H.
assert(G:Ydd e hp owns[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,YcM kv(Yau r)cell ->exists b n,YnU owns[]b n/\YC b n cell).
{ intros cell Q;destruct(Cover cell Q)as(b&n&O&C);exists b,n;split;[left;exact O|exact C]. }
destruct(YemP e z hp owns r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Fit He Al Lim Me Ht Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&Keep).
exists stop,new;split;[exact Hz|split;[exact(proj1 Span)|split;[apply(YiL z _ stop _);[reflexivity|exact Tz]|split]]].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
- intros b n a O C;exact(Keep b n a(or_introl O)C).
Qed.
  Theorem level4_reached_tablesL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:Yn m h0 ->w2n h0<=w2n Yy ->Ylu bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->YBQ s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->linked_companion s5(n2w 88)tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 -> (exists hp,Yn s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yy) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab -> (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->eval u(YMj 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)) -> (forall u,reached YOq s5 YQp u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejH m h0 bo arr pl rows n bs cells u(clock site)) -> (exists st pad,Yb6 s5 st pad YG) ->caller_path YnP YcQ site YOq s5 ->(YP8 s5(n2w 88)tab_ak 52 56 -> (YbG site mv) /\Ya site(strlit "m")mv/\(YN6 site mv h0 tab/\(eval s5(YMj 152)=Some(ValWord(n2w 0)) ->YejM site mv h0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl site mv field=Yl s5 mv field) /\(forall recipient,eval s5(YMj 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yl site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells m h0 site/\ forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 -> (forall u,reached YOq s5 YQp u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejI u(clock site)x) ->memory site x=memory s5 x.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk CmA5 CmK5(hp5&Hp5&Al5&Lo5&Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r&Er&Rr)GA(st&pad&Lay5)R.
pose proof(Yein m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n YG<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(Yeiz s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p&nb&Hp&Av& -> &Mm6&Dm6&Bm6&Cm6&Gm6&Hn6&Room6&Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yn in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as<-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in*.
set(H6:=Yab hp5(n2w 8))in*.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:Yn s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in*;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)by(intros y Ny;unfold s6;rewrite Yhf by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(YEX bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply YJf;apply(Yedy bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hp5 in Q;injection Q as<-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(Yej6 k In)). }
assert(Ti6:YBQ s6(n2w 88)tab 20 24 tab_ak).
{ apply(YejD s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold Yn in Hs';rewrite Hp5 in Hs';injection Hs' as<-;exists H6;split;[exact Hs6|split;[exact(Ymf _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(YMj 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:Yb6 s6 st pad YG).
{ destruct Lay5 as(Ks&Kp&Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
  destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7&E7&R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))by exact(YejK s6(YMj 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Post:(r=n2w 0 ->Yl s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl s7 mv field=Yl s6 mv field) /\(forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 -> (forall u,reached YOq s5 YQp u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejI u(clock site)x) ->memory s7 x=memory s6 x) /\frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\ FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\ FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6/\ (forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\ exists H7 kv,Yn s7 H7/\aligned 3 H7=true/\w2n H6<=w2n H7<=w2n Yy/\ memory s7(mv+n2w 32)%w=panSem.Word kv/\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\ (r=n2w 0 ->aligned 3 kv=true/\w2n H6<=w2n kv/\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv/\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv/\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(YQp,s6)=(None,s7))in E7.
assert(A6:reached YOq s5 Yej0 s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached YOq s5 Yej1 s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached YOq s5 YQp s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(YejJ m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad(clock site)H0 Im Sp(GA s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate)))T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh Hs6 ltac:(exact(Ymf _ _))Lim6 Lay6 E7)as(Code7&Field7&W7&P7&M7&B7&Lc7&D7&K7& (H7&ctv&Hh7&Ah7&Act&Lc&Rc&Li7&Mw) &Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[intros x A Z GAword;exact(W7 x A Z(GAword s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate))))|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(Yej2,s6)=(None,s7))in E7.
destruct(YejE m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)as(Field7&W7&P7&M7&B7&L7&G7&D7&K7&Mw&Dw).
split;[contradiction|].
split;[exact Field7|].
split;[intros x A Z _;apply W7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yn;rewrite G7;exact Hs6|split;[exact(Ymf _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7&Field7&W7&P7&M7&B7&La7&Lk7&Lm7&D7&K7&H7&kv&Hh7&Ah7& (Lo7&Hi7) &Mw7&Dw&IfCreate&IfCall&Cov).
assert(Ti7:YBQ s7(n2w 88)tab 20 24 tab_ak).
{ apply(YejD s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold Yn in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as<-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
  destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7&E8&R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8&E9&R9).
destruct(Yej7 s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w136&_&K8&_&_&L8&G8&D8&B8&C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c/\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)by(intros c Oc E;subst c;rewrite Yyq in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(YEX bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:YBQ s8(n2w 88)tab 20 24 tab_ak).
{ apply(YejD s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold Yn in*;rewrite G8;exact Hs'|unfold Yn in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as<-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite Yyq by lia;lia]).
assert(Hh8:Yn s8 H7)by(unfold Yn;rewrite G8;exact Hh7).
assert(CmA8:linked_companion s8(n2w 88)tab 20 3).
{ apply(companion_keep_above s5 s8 tab 20 3 hp5 H7 CmA5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
assert(CmK8:linked_companion s8(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s5 s8 tab_ak 52 7 hp5 H7 CmK5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
  destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9&E10&R10).
pose proof Ti8 as(hq&a&Hq&Alq&Limq&Ctq&Outq&Endq).
unfold Yn in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as<-.
pose proof(YhM s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88/\len=w2n tab-88) \/(b=tab_ak/\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(Yej5 s8 _(mv+n2w 32)%w kv);[exact(Ybg s8(strlit "m")mv(n2w 32)ltac:(unfold Ya;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,Yn s8 hp/\aligned 3 hp=true/\w2n hp<=w2n Yy/\Y0N s8 hp tab 20 24 a/\ forall b len,owns b len ->YoM b len tab(array_keys a)(array_nodes a)(array_order a)(Yc5 a)24/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold YoM,YU.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,YcM kv 20 c ->exists b len,owns b len/\YC b len c).
{ intros c Q;destruct Cov as[(C1&C2)|(C1&C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(Y0d(n2w 88)tab kv 20 Yeiq At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(Y0d tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in*;change(w2n Yy)with 2952790016 in Hi7;destruct Cov as[(_&C2)|(_&C2)];lia. }
destruct(Yeix s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)as((stop&anew&Stop&Contents&Apart) &Kept9& (hu9&ht9&Hu9&Ht9&At9&Lo9&Hi9) &L9&D9&B9&C9&Keys9).
unfold Yn in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as<-.
destruct CmA8 as(ha&ra&Ha&Ara&Bra&Lra&Tra&Apa).
assert(Eh:ha=H7)by(unfold Yn in Ha;rewrite Hh8 in Ha;injection Ha as ->;reflexivity);subst ha.
pose proof Tra as((_&_&_&RepA) &_);rewrite Ara in RepA.
pose proof(Ye4N s8 H7 H7 tab _ _ _ _ _ _ RepA(YKU s8 H7 tab 20 24 a Ctq))as Ea.
assert(ApO:Yav owns ra).
{ intros b len c k[(-> & ->)|(-> & ->)]Seg.
- pose proof(Apa(n2w 88)(w2n tab-w2n(n2w 88:word 64))c k(conj eq_refl eq_refl)Seg)as Sa.
unfold YU in*;rewrite W88 in*;lia.
- unfold YV in Seg;rewrite Ara,Ea in Seg;unfold table_stride in Seg;rewrite Lra in Seg.
pose proof(Endq c k Seg);unfold YU;lia. }
destruct(insert_call_linked s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv H7 ra owns M8 E10 ltac:(rewrite L8;exact La7)Ek Hh8 Ah7 Hi7 Tra Ara ApO ltac:(intros b0 n0[(-> & ->)|(-> & ->)];rewrite ?W88;lia)ltac:(rewrite Bra;intros cell Q;destruct(Cover cell Q)as(b0&n0&O&C);exists b0,n0;exact(conj O C))ltac:(rewrite Bra;exact Fitk))as(stopA&newA&HA&LeA&TA&ApA&KeepA).
assert(CmA9:linked_companion s9(n2w 88)tab 20 3).
{ exists stopA,(YdP ra newA);split;[exact HA|split;[exact Ara|split;[exact Bra|split;[exact Lra|split;[exact TA|]]]]].
intros b0 n0 c k(-> & ->)Seg;rewrite W88.
exact(ApA(n2w 88)(w2n tab-88)c k(or_introl(conj eq_refl eq_refl))Seg). }
assert(CmK9:linked_companion s9(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s8 s9 tab_ak 52 7 H7 stopA CmK8 Hh8 HA LeA D9 B9).
intros c C1 C2;exact(Kept9 tab_ak(w2n H7-w2n tab_ak)c(or_intror(conj eq_refl eq_refl))ltac:(unfold YC;lia)). }
pose proof(YI _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(YEX bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hh8 in Q;injection Q as<-.
apply YJf;apply(Yeeo m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc&Hc&Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold YC;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(Yedx bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n YG)with 2701132496 in*;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
  destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9&E11&R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10&E12&R12).
destruct(Yej7 s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9 ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as<-;eauto))as(w152&E152&K10&W152&A152&L10&G10&D10&B10&C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(YEX bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite Yyq in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11&E13&R13).
destruct(Yej7 s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as<-;eauto))as(w160&E160&K11&W160&A160&L11&G11&D11&B11&C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(YEX bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply YJf;apply(Yedz bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite Yyq in A by lia;lia. }
pose proof(YejL _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
assert(HA11:Yn s11 stopA)by(unfold Yn in*;rewrite G11,G10;exact HA).
assert(Far:forall c:word 64,w2n tab<=w2n c ->memory s11 c=memory s9 c).
{ intros c C;rewrite K11,K10;[reflexivity| |];intros E;subst c;rewrite Yyq in C by lia;lia. }
assert(CmA11:linked_companion s11(n2w 88)tab 20 3).
{ apply(companion_keep_above s9 s11 tab 20 3 stopA stopA CmA9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;exact(Far c C1). }
assert(CmK11:linked_companion s11(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s9 s11 tab_ak 52 7 stopA stopA CmK9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;apply Far;lia. }
assert(Links:YbG s11 mv).
{ change(w2n mv+176<=w2n(theWord(Yl s11 mv 152)) /\w2n(theWord(Yl s11 mv 152))+88<=w2n(theWord(Yl s11 mv 160))).
assert(A:Yl s11 mv 152=Word tab).
{ unfold Yl;rewrite K11;[pose proof E152 as Q;cbn[eval]in Q;rewrite L9,L8,La7 in Q;injection Q as<-;exact W152|].
intros E;apply(f_equal w2n)in E;rewrite !Yyq in E by lia;lia. }
assert(B:Yl s11 mv 160=Word tab_ak).
{ unfold Yl;pose proof E160 as Q;cbn[eval]in Q;rewrite L10,L9,L8,Lk7 in Q;injection Q as<-;exact W160. }
rewrite A,B;cbn[theWord];split;[exact Mt|exact Gk]. }
split.
{ intros Tk5;split;[exact Links|];split;[unfold Ya;rewrite L11,L10;exact Lm9|].
split.
2:{ split.
2:{ intros recipient Eval Nz;pose proof(Er s5 eq_refl eq_refl eq_refl)as Read.
rewrite Read in Eval;injection Eval as<-;rewrite<-(IfCall Nz).
unfold Yl;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yyq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88,Yyq by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8. }
intros field Small;unfold Yl in*;assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yyq;lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yyq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w field)%w(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);rewrite(Field7 field Small),Mem6;reflexivity. }
pose proof(eq_trans(eq_sym Stop)Ht9)as Eq;injection Eq as<-.
assert(H11:Yn s11 stop)by(unfold Yn;rewrite G11,G10;exact Stop).
assert(Bak:sourceBase<=w2n tab_ak)by lia.
pose proof(Yeiu s5(n2w 88)tab_ak 52 56 hp5 Tk5 Bak ltac:(lia)Hp5)as Tk.
assert(Tk11:YBQ s11(n2w 88)tab_ak 52 56 hp5).
{ apply(YejD s5 s11 tab_ak 52 56 7 hp5 Tk Bak ltac:(lia)ltac:(left;right;left;reflexivity)eq_refl).
- rewrite D11,D10,D9,D8,D7;exact D6.
- rewrite B11';exact(eq_sym B5).
- intros h H;pose proof(eq_trans(eq_sym H)Hp5)as E;injection E as<-;exists stop;split;[exact H11|split;[exact At9|lia]].
- intros x X Y;rewrite K11,K10 by(intros E;subst x;rewrite Yyq in X by lia;lia).
rewrite(Kept9 tab_ak(w2n H7-w2n tab_ak)x(or_intror(conj eq_refl eq_refl)))by(unfold YC;lia).
rewrite(K8 x(Ne136 x ltac:(right;left;lia))),(K7 x ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
destruct Tk11 as(hk&knew&Hk&_&_&Ck&_&KEnd).
pose proof(eq_trans(eq_sym Hk)H11)as Eq;injection Eq as<-.
set(aa:=Build_table_instance tab 20 3 anew).
set(ak:=Build_table_instance tab_ak 52 7 knew).
assert(Ar:YaD s9 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|exact Contents]]]. }
assert(A11:YaD s11 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[exact(proj1(proj2(proj2 Ar)))|]]].
apply(Yf8 s9 s11 hk hk tab 20 24 3 anew Contents(N.le_refl _) (or_introl(or_introl eq_refl))eq_refl).
- rewrite D11,D10;reflexivity.
- rewrite B11,B10;reflexivity.
- intros b len x Seg[X Y];pose proof(proj1(Ydo s9 hk aa b len Ar Seg))as Begin.
change(w2n tab<=w2n b)in Begin;rewrite K11,K10 by(intros E;subst x;rewrite Yyq in X by lia;lia);reflexivity. }
assert(K11r:YaD s11 hk ak).
{ split;[exact Bak|split;[left;right;left;reflexivity|split;[change(8<=56);lia|exact Ck]]]. }
assert(S152:Yao s11 mv 152 tab).
{ split;[rewrite D11,D10;exact A152|];unfold Yl;rewrite K11.
- cbn[eval]in E152;rewrite L9,L8,La7 in E152;injection E152 as<-;exact W152.
- intros E;apply(f_equal w2n)in E;rewrite !Yyq in E by lia;lia. }
assert(S160:Yao s11 mv 160 tab_ak).
{ split;[rewrite D11;exact A160|];cbn[eval]in E160;rewrite L10,L9,L8,Lk7 in E160;injection E160 as<-;exact W160. }
destruct(YeiY s11 hk mv tab tab_ak H7 aa ak eq_refl eq_refl Gk eq_refl eq_refl eq_refl eq_refl S152 S160 A11 K11r ltac:(apply(proj2(YfK _ _));intros b l I;exact(Apart b l(or_intror I)))ltac:(intros b l Sg;pose proof(KEnd b l Sg);lia))as(Rows&Both&Unique&Floor).
split.
2:{ intros Rzero;pose proof(Er s5 eq_refl eq_refl eq_refl)as Er5;rewrite Rzero in Er5;injection Er5 as EqR.
destruct(IfCreate ltac:(congruence))as(AlKey&KeyLow&KeyEnd).
split.
{ unfold Yl;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yyq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 104)%w(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88,Yyq by lia;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;rewrite Yyq by lia;lia).
apply Code7;congruence. }
exists kv,hp5,H7,hk,[aa;ak].
split.
- unfold Yl;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yyq in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88,Yyq by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8.
- split;[exact H11|split;[exact AlKey|split;[lia|split;[lia|split;[lia|split;[lia|split]]]]]].
+split;[exact Fitk|intros x Q;exists hp5,(w2n H7-w2n hp5);split;[auto|]].
exact(Y0d hp5 H7 kv 20 Al5 Ah7 ltac:(lia)ltac:(lia)x Q).
+split;[exact Rows|intros q[<-|[<-|[]]];split;[exact A11| |exact K11r|]].
*intros b len Seg.
assert(Away:YU tab_ak(w2n H7-w2n tab_ak)b len).
{ apply(proj2(YfK owns aa)Apart tab_ak _ b len(or_intror(conj eq_refl eq_refl))Seg). }
unfold YU in*;lia.
*intros b len Seg;pose proof(KEnd b len Seg);unfold YU;lia. }
exists hk,[aa;ak];split;[exact H11|split;[exact At9|split;[exact Hi9|split;[exact Hm|split;[exact Mt|split;[lia|]]]]]].
exact(conj Rows(conj Both(conj Unique Floor))). }
split;[exact P11|].
intros x A Z Lookup;rewrite K11,K10 by(intros E;subst x;rewrite Yyq in Z by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)x(or_introl(conj eq_refl eq_refl)))by(unfold YC;rewrite W88;change(w2n YG)with 2701132496 in A;lia).
rewrite(K8 x(Ne136 x ltac:(left;lia))),(W7 x A Z Lookup),Mem6;reflexivity.
Qed.
  Theorem warming_from_framed_msg_tablesL {F}(a:state 64 F)mv bo arr pl rows n bs cells site(watch:word 64->Prop): (forall x,watch x ->w2n YG<=w2n x/\w2n x+8<=w2n mv) ->mapped a ->Yn a mv ->w2n mv<=w2n Yy ->Ylu bo arr pl rows n bs cells a ->(exists c,cells c) -> (forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YG<=w2n x) -> (exists st pad,Yb6 a st pad YG) -> (exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv/\w2n kv+20<=w2n mv) -> (exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\ w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n mv) -> (forall sn s1 tab,reached Ykj a Yut sn ->child_run Yut sn YMm s1 ->Yn sn tab -> (exists base,FLOOKUP(globals s1)YEB=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) /\ (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YC lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) /\ (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 -> (forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YMj 152)=Some(ValWord r)) /\ (r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab))) -> (forall u,reached Ykj a YQp u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->YejH a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YejI u(clock site)x) ->caller_path YnP YcQ site Ykj a ->(exists first,(YbG site mv) /\Ya site(strlit "m")mv/\YN6 site mv mv first/\ (forall valid,(forall sn s1 tab,reached Ykj a Yut sn ->child_run Yut sn YMm s1 ->Yn sn tab ->YejS s1 mv valid) ->YejT site mv valid) /\YejU a site mv/\YejV a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch x ->memory site x=memory a x.
Proof.
intros Bounds Ma Ha Lh Ia Cells Sp(st&pad&Lay)(kv&Lsa&Ks1&Ks2)(akv&nk&Laka&Lnka&Nb&A88&Aend)Keys GA R.
pose proof(Yein a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply YJf;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached Ykj a(DecCall(strlit "m")One(strlit "msg_new")[]Y11)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached Ykj a Y11(set_var(strlit "m")v(set_locals(locals a)mid)))by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:Yede(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(Yee0 a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow&Low&Keys0).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_).
pose proof Ev as Ev';rewrite(Yak _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid& ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid&_&Bmid&_).
pose proof(YI _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(Yab mv(n2w 176))).
{ pose proof(YejO mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=Yab mv(n2w 176))in*.
pose proof(YEX bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply YJf;apply(Yedy bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in*.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(YejQ YejP Yut Ykj a sm site mv Path Qm Msm Lmm ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as(sn&Psn&Qsn&Ksn&Lsn&Gsn&Dsn&Bsn&Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(YEX bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply YJf;apply(Yedz bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:Yn sn tab)by(unfold Yn;rewrite Gsn;exact Hmid).
pose proof(YEX bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_&_& (q&Q&Ql&Qh) &_).
unfold Yn in Q,Hsn;rewrite Hsn in Q;injection Q as<-.
destruct(YejR a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;exact(Ymf _ _))ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia)Psn)as(s1&tab' &stop&P1&Cr1&La1&Created&Tab1&Pf1&M1&B1&Lc1&Low1).
unfold Yn in Tab1;rewrite Hsn in Tab1;injection Tab1 as<-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP&KA& (r&Er&Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite Yhf by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached Ykj a YMm s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(level2_walkL a mv bo arr pl rows n bs cells s1 tab stop site Ykj a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia) (Ymf _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 CmA3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(level3_table_keysL a mv bo arr pl rows n bs cells s3 tab site Ykj a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 CmA3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak CmA5 CmK5 Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
assert(Origin:forall u,reached YOq s5 YQp u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejH a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->YejI u(clock site)x).
{ intros u Rcre Mem Send;apply(GA u(reached_trans _ _ _ _ _ _ Q5 Rcre)).
- rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
- intros x X1 X2;rewrite Mem,(Mc5 x X1 ltac:(lia)),(Mc3 x ltac:(unfold YC;change(w2n lo)with 88;lia)), (Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x X2). }
enough(Result:(YP8 s5(n2w 88)tab_ak 52 56 ->(YbG site mv) /\Ya site(strlit "m")mv/\(YN6 site mv mv tab/\(eval s5(YMj 152)=Some(ValWord(n2w 0)) ->YejM site mv mv)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl site mv field=Yl s5 mv field) /\(forall recipient,eval s5(YMj 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yl site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells a mv site/\forall x,w2n YG<=w2n x ->w2n x+8<=w2n mv -> (forall u,reached YOq s5 YQp u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->YejI u(clock site)x) ->memory site x=memory s5 x).
{ destruct Result as(Tables&Fr&Kept);destruct(Tables Tk5)as(Links&Bind& (Pair&CreatedKey) &Field&Dest).
assert(Header:YejU a site mv).
{ intros field value Size Init;rewrite(Field field Size);unfold Yl.
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yyq;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w field)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w field)%w ltac:(unfold YC;change(w2n lo)with 88;lia));exact(Init sn s1 tab Qsn Cr1 Hsn). }
assert(Older:YejV a site mv).
{ intros x Floor Below Lookup;rewrite(Kept x Floor Below).
- change(w2n YG)with 2701132496 in Floor.
rewrite(Mc5 x ltac:(lia)ltac:(lia)),(Mc3 x ltac:(unfold YC;change(w2n lo)with 88;lia)), (Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x Below).
- intros u AtU Mem Send;apply(Lookup u(reached_trans _ _ _ _ _ _ Q5 AtU)).
+rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
+intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YC;change(w2n lo)with 88;lia)), (Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2). }
split;[|split;[exact Fr|]].
- exists tab;split;[exact Links|split;[exact Bind|split;[exact Pair|split;[|exact(conj Header Older)]]]];intros valid Seed.
destruct(Seed sn s1 tab Qsn Cr1 Hsn)as(key&Target&Read&Safe);exists key;split.
2:{ split;[|exact Safe].
assert(Read5:eval s5(YMj 152)=Some(ValWord key)).
{ pose proof(Er s1 eq_refl eq_refl(fun x _ _=>eq_refl))as E1.
rewrite Read in E1;injection E1 as<-.
apply Er;[rewrite Lc5,Lc3 by discriminate;reflexivity|rewrite Ad5;exact Ad3|].
intros x Lo Hi;rewrite(Mc5 x Lo ltac:(lia));apply Mc3;unfold YC;change(w2n lo)with 88;lia. }
split;[exact(Dest key Read5)|intros ->;exact(CreatedKey Read5)]. }
rewrite(Field 24 ltac:(lia));unfold Yl in*.
assert(Off:w2n(mv+n2w 24)%w=w2n mv+24)by(apply Yyq;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w 24)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w 24)%w ltac:(unfold YC;change(w2n lo)with 88;lia));exact Target.
- intros x W;destruct(Bounds x W)as(Floor&Below).
exact(Older x Floor Below(fun u AtU Send Keep=>proj2(GA u AtU Send Keep)x W)). }
apply(level4_reached_tablesL a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(Ymf _ _)Atk Ti5 Gk CmA5 CmK5 Hp5 M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab);[|intros u Rcre Mem Send;exact(proj1(Origin u Rcre Mem Send))| |exact R5].
+exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
*rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
*rewrite Du,Ad5;exact Ad3.
*intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YC;change(w2n lo)with 88;lia.
+destruct Lay as(Ks&Kp&Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&_) & (Cp&_) &_).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs&Bp&_).
destruct(Yai _ _ Cs Ykj a YOq s5(proj1 Ma)Bs Q5)as(_&Gs).
destruct(Yai _ _ Cp Ykj a YOq s5(proj1 Ma)Bp Q5)as(_&Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
End Qcsk.
Module Qcsl.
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
Import QG QJ QQ QaX QU QN QT Qad Qac QY QaJ Qoy Qan QIm Qb2M Qb2V Qb2U QlD Qb2K Qae Qb2e Q6C Qb14 Qkp Qiz Qbj Qa5 Qb1J QEm QRK QaM Qb2L Qai Qb2f Qlu QBs Qb2g Qb34 Qyo Qag QHq Qb3I Qb3H QR4 Qcsk QnO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem ordinary_environment_warming_frame_links {F}(start mid site:state 64 F)lower bo arr pl rows n bs cells(watch:state 64 F->word 64->Prop):let inv:=Ylu bo arr pl rows n bs cells(F:=F)in(forall e h,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->inv e ->Yn e h ->forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n h) ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Ydn false)mid ->lower<=clock site ->caller_path YnP YcQ site(Ydn false)mid -> (exists c,cells c) ->w2n YG<=w2n pl ->w2n bs<=w2n bo -> (forall e,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->inv e/\Yejt e bs(w2n YG)) -> (forall e a mv,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->(forall h,Yn e h ->w2n h<=w2n mv) ->warming_key_count a/\warming_row_inputs a) -> (forall e a u mv,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->Yn a mv ->(forall h,Yn e h ->w2n h<=w2n mv) ->reached Ykj a YQp u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\YekB u key(creation_watched a mv bs pl rows n bo arr cells) /\forall x,watch e x ->YekB u key(fun y=>y=x)) -> (forall msg,Ya site(strlit "m")msg ->YbG site msg) /\inv site/\ ((forall e,caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->YpK e bs bo arr) ->YpK site bs bo arr) /\ exists e,caller_path Ye0 Yen e(Ydn false)mid/\lower<=clock e/\ YemM e site/\YemL e site/\forall x,watch e x ->memory site x=memory e x.
Proof.
intros inv WordRange M B U P Mid Cut Path Cells Pl Bs Env Warm Creation.
destruct(Yw0 Ymc YnP _ _ _ _ _ Path(proj1 ordinary_message_cuts))as(a&ToA&After).
destruct(Yw0 Ye0 Ymc _ _ _ _ _ ToA(proj2 ordinary_message_cuts))as(e&ToE&EtoA).
pose proof(cut_path_reaches _ _ _ _ _ ToA)as Rma;pose proof(cut_path_reaches _ _ _ _ _ After)as Ras.
pose proof(cut_path_reaches _ _ _ _ _ EtoA)as Rea.
pose proof(Yay _ _ _ _ Ras)as Ta;pose proof(Yay _ _ _ _ Rea)as Te.
destruct(Env e ToE ltac:(lia))as(Ie&Fl).
pose proof(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ ToE))as AtE.
destruct(Yejz start e a bo arr pl rows n bs cells M B Cells AtE EtoA Pl Bs Fl Ie)as(mv&Ha&Limit&Ia&Sp&Lay&Order).
pose proof(reached_trans _ _ _ _ _ _ Mid Rma)as AtA.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
destruct(YeYH start mid lower M B U P Mid ltac:(pose proof(Yay _ _ _ _ Rma);lia))as(h&fp&sp& [H _] &Lo&Hi&_).
destruct(Warm e a mv ToE ltac:(lia)EtoA ToA ltac:(lia)Ha Limit Order)as((k&Nk&Bound) &Keys).
assert(NkVal:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w;apply N.mod_small;change(k<18446744073709551616);lia).
destruct(Yejc mid a h mv(n2w k)(path_mapped _ _ _ _ M Mid)H ltac:(unfold sourceBase in Lo;lia)Hi ToA Ha Nk ltac:(rewrite NkVal;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite NkVal;lia))as(KS&KK).
destruct(Ybxe start e Yen M B eq_refl AtE)as(eh&He&_&Le&_).
assert(Me:mapped e)by exact(path_mapped _ _ _ _ M AtE).
assert(WordBounds:forall x,watch e x ->w2n YG<=w2n x/\w2n x+8<=w2n mv)by(intros x W;pose proof(WordRange e eh ToE ltac:(lia)Ie He x W);pose proof(Order eh He);lia).
assert(Fr:(exists first,(YbG site mv) /\Ya site(strlit "m")mv/\YN6 site mv mv first/\ (forall valid,(forall sn s1 tab,reached Ykj a Yut sn ->child_run Yut sn YMm s1 ->Yn sn tab ->YejS s1 mv valid) ->YejT site mv valid) /\YejU a site mv/\YejV a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch e x ->memory site x=memory a x).
{ apply(warming_from_framed_msg_tablesL a mv bo arr pl rows n bs cells site(watch e)WordBounds Ma Ha Limit Ia Cells Sp ltac:(exists Yc1,Yc0;exact Lay)KS KK).
- intros sn s1 tab Q Cr Hp;destruct(Keys sn s1 tab Q Cr Hp)as(KA&TX);split;[|exact(conj KA TX)].
destruct(Yekd start sn s1 tab M B(reached_trans _ _ _ _ _ _ AtA Q)Hp(reached_child _ _ _ _ _ _(reached_root _ _)Cr))as(base&Pb&L&R).
exists base;split;[exact Pb|split;[change(w2n(n2w 88:word 64))with 88;change(w2n YG)with 2701132496 in L;lia|exact R]].
- intros u R Sender Keep;destruct(Creation e a u mv ToE ltac:(lia)EtoA ToA Ha Order R Sender Keep)as(key&Name&Pair&Words).
split;[exact(YekH a u mv bo arr pl rows n bs cells(clock site)key Ha Ia Name Pair)|].
intros x W;exact(YekI u key(clock site)x(path_mapped _ _ _ _ Ma R)Name(Words x W)).
- exact After. }
destruct Fr as((first&Links&Named&Tables&Target&Header&Older) &Fr&Words).
assert(Fa:frozen bo arr pl rows n bs cells e eh a).
{ apply(Yejs start e a eh bo arr pl rows n bs cells Yc1 Yc0 M AtE EtoA He Le Cells Ie);[|exact(Yejy start e M B AtE)].
intros d x D Read;exact(Yejv e eh bs pl rows n bo arr d _ He(proj2 Ie d D)Pl Bs Fl x Read). }
split;[intros msg0 Hm0;unfold Ya in Named,Hm0;rewrite Named in Hm0;injection Hm0 as<-;exact Links|].
split;[exact(Yedw bo arr pl rows n bs cells a mv Cells Ma Ia Ha site(path_mapped _ _ _ _ Ma Ras)(reached_byte_order _ _ _ _ Ras)Fr)|].
split.
2:{ exists e;split;[exact ToE|split;[lia|split]].
- pose proof(path_mapped _ _ _ _ Ma Ras)as Ms.
destruct(YEX bo arr pl rows n bs cells e eh a Ma(reached_byte_order _ _ _ _ Rea)Fa)as(_&_&_&_&K1).
destruct(YEX bo arr pl rows n bs cells a mv site Ms(reached_byte_order _ _ _ _ Ras)Fr)as(_&_& (top&Ht&Low&High) &_&K2).
split;[exists eh,top;pose proof(Order eh He);split;[exact He|split;[exact Ht|lia]]|].
split;[exact(reached_trans _ _ _ _ _ _ Rea Ras)|].
split;[rewrite(proj2 Ms);exact(eq_sym(proj2 Me))|split;[exact(reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Rea Ras))|]].
intros key[->|In].
+exact(proj2(Yai _ _(proj1 message_transaction_pointer)_ _ _ _(proj1 Me) (proj2(proj2 environment_sender_slots)) (reached_trans _ _ _ _ _ _ Rea Ras))).
+rewrite(K2 key In);exact(K1 key In).
- split.
{ intros fence Fence Seed;exists mv,first;split;[exact Named|split].
- destruct Tables as(top&warm&Ptr&Al&Lim&Room&Tail).
exists top,warm;split;[exact Ptr|split;[exact Al|split;[exact Lim|split;[exact(Order fence Fence)|exact Tail]]]].
- split;[|exists a;exact(conj EtoA(conj Ras(conj Ma(conj Ha(conj Limit(conj Order(conj Header(conj Older(YemA start a site mv(proj1 M)Ma Ha Limit AtA Header)))))))))].
apply(Target(YemI e));intros sn s1 tab Q Edge Tab.
exact(proj2(YemJ start e a sn s1 mv tab M B AtE EtoA Ha Limit Order Seed Q Edge Tab)). }
intros x W;rewrite(Words x W).
destruct(WordRange e eh ToE ltac:(lia)Ie He x W)as(Floor&BoundX);exact(Yekj e a eh _ _ x Me He Le(Yejy start e M B AtE)EtoA Floor ltac:(lia)). }
intros Before;destruct Cells as(c&C).
apply(Yeke a site mv bs pl rows n bo arr c cells Ma(path_mapped _ _ _ _ Ma Ras) (reached_byte_order _ _ _ _ Ras)Ha C(proj2 Ia c C));[|exact Fr].
apply(Yeke e a eh bs pl rows n bo arr c cells Me Ma(reached_byte_order _ _ _ _ Rea)He C(proj2 Ie c C) (Before e ToE ltac:(lia))).
exact Fa.
Qed.
End Qcsl.
Module Qcsm.
  Import Qww.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QSa QdB Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qas Qaa QZ Qab QU Qad Qac QcX QaP.
Import panLang.
Import Qaw QT QaJ.
Import QaM Qoy ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qp9 QU6.
Import extra.
Import SiteTracker QbL.
Import QIm QXx Qag Qez Qa7 Qb2j QcF5 Qxa QHm QAF QAo Qb8 Qlu QR4 QlD Qb2U Qb2V Qb34 Qb2t QcF6 Qb3I QHz QeD QcF7 QpL QcF8 QcF9 Qnh QcFB QOF QaQ QdB Qan QaT Qau Qaa QcX QaP.
Import QqP QU6 QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaJ Qak QbY Qc4 Qcc QZ Qae Qad Qab Qoy Qiz Qas QaM Qa5.
Import Parameters.
Import Qc4 Qak Qoy QHm.
Import Qb2t QcFD QR4 Qas Qcc Qan Qae QG QJ Qa5 QY QaJ Qai QU QN QT QQ Qah Qaf Qac QeD QSa QIm QlD Qb3I Qad Qww Qnh QZ QOF QHz QcFV QcFW QcFX Qcsl QnO.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem ordinary_prefix_layout_links_reach input ctxt s0 k b first lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylu bo arr pl rows n bs cells(F:=HostMemory.HostMemory)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->(exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) -> (forall pre mid e a mv,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YVo e) ->forall pre m site,reached QG.entry_call start Yaf pre ->inv pre ->Yl pre bo 24=Yl first bo 24/\YpK pre bs bo arr ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path YnP YcQ site(Ydn false)m ->lower<=clock site ->inv m ->YeYP bo arr pl rows n bs cells m -> (forall msg,Ya site(strlit "m")msg ->YbG site msg) /\ inv site/\ ((forall e,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->YpK e bs bo arr) ->YpK site bs bo arr) /\exists e,caller_path Ye0 Yen e(Ydn false)m/\ lower<=clock e/\YemM e site/\Yl site bo 24=Yl e bo 24/\ (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) /\ (forall prop,YuN e bs prop ->YuN site bs prop) /\ (forall protected,88<=w2n protected ->w2n protected<=w2n arr -> (YhkN e bs pl rows n bo arr protected/\YVo e/\Yg3d e bs) ->YhkP e lower ->forall c,cells c ->YPd start site bo arr pl rows n bs c protected).
Proof.
intros D start inv U P Beacon Cut Name Mf Catalog Receipt Seed Cells Low Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yz9 input ctxt s0 k b lower pl D U P Beacon Cut Name)as Digits.
destruct(Yn4 input ctxt s0 k b lower D U P Cut Beacon)as(other&hdr&block&count&_&Nib&Sponge&Pl&_).
unfold Ya in Name,Pl;rewrite Name in Pl;injection Pl as<-.
intros pre m site At Initial ReceiptPre Fresh Path TimeS Im Tables.
assert(Mid:reached QG.entry_call start(Ydn false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof Receipt as(pub&rcs&receipt_count&_&_&_&Order&Before&RcEnd&_).
destruct ReceiptPre as(PtrPre&SepPre).
pose proof Cells as(c&C);pose proof Initial as(_&Cats).
assert(Fsite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YeiS start pre m lower bs pl rows n bo arr c M(Yac _ _ _ D)U P ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia)Fsite Fresh(Cats c C)SepPre)as(Keep&Gap).
pose proof(eq_trans Keep PtrPre)as Ptr.
set(slot:=(bo+n2w 24)%w).
assert(Slot:w2n slot=w2n bo+24).
{ unfold slot;apply Yo;pose proof(proj1 Initial)as(hp&buf&bs0&tab&_&_&_&Bound&_);pose proof(w2n_lt arr);lia. }
set(watch:=fun(e:state 64 HostMemory.HostMemory)(x:word 64)=>w2n YG<=w2n x/\forall h,Yn e h ->w2n x+8<=w2n h).
assert(Hits:forall e a u mv,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->Yn a mv -> (forall h,Yn e h ->w2n h<=w2n mv) ->reached Ykj a YQp u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->exists key,Ya u(strlit "sender")key/\forall protect,YekB u key protect).
{ intros e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep.
destruct(Yhky input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap c C)as(out&p&q&tx&log&buf&dir&floor&key&_&_&_&Tail&Align&_&Sq&_&_&_&Present&Layout&SB&Lower).
assert(Se:Ya e(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Tail(proj1 environment_sender_slots));exact Sq).
destruct(Yelh start e a u bs pl rows n bo arr tx log buf key mv _ M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))ToA R Bound Send MemKeep Layout(or_intror(conj eq_refl eq_refl))Align SB ltac:(lia)Se Present)as(Named&Hit).
exists key;split;[exact Named|intro protect;exact(YelS u tx key _ Hit)]. }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbG site msg) /\inv site/\((forall e,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->YpK e bs bo arr) ->YpK site bs bo arr) /\ exists e,caller_path Ye0 Yen e(Ydn false)m/\lower<=clock e/\ inv e/\YemM e site/\YemL e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&ToE&TimeE&Ie&Data&AtMessage&Preserved);split;[exact Lk|];split;[exact I|split;[exact Rows|exists e;split;[exact ToE|split;[exact TimeE|split;[exact Data|split]]]]].
- apply(Preserved slot);split;[pose proof Catalog as((_&_&PlEnd&_) &_);lia|].
intros h H;pose proof(proj2 Ie c C)as(_&_& (eh&log&buf&items&r&He&_&_&_&BL&BH&_) &_).
unfold Yn in H,He;rewrite H in He;injection He as<-.
pose proof(proj1 Ie)as(h0&kb&bs0&tab0&_&_&_&Bound&_);lia.
- assert(Older:forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
{ intros h x H Floor Room;apply Preserved;split;[exact Floor|].
intros h' H';pose proof(eq_trans(eq_sym H)H')as E;injection E as<-;exact Room. }
split;[exact Older|split].
{ intros prop R0;refine(YhkJ e site bs pl rows n bo arr c prop(proj2 Ie c C)_ Data Older R0).
pose proof Catalog as((_&_&EndPl&_) &_);lia. }
intros protected LoProtected HiProtected(GapE&RecipientSeed&InBlock)Count d Dd.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh ToE TimeE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap d Dd)as(tx&log&buf&dir&floor&key&storage&J&B&_&BufLo&EndB&Floor&_&SenderQuery&StorageLo&L&Scan&Empty&SenderE&_).
pose proof(cut_path_reaches _ _ _ _ _ Path)as ToSite.
pose proof(cut_path_reaches _ _ _ _ _ ToE)as Env.
assert(LocalSite:reached Yaf pre YcQ site)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact ToSite]).
pose proof(YJ _ _(proj1 M)_ _ At)as PreCode.
pose proof Data as((fence&h&Fence&Limit) &_);pose proof(proj1 L)as Group.
assert(SB:w2n YG<=w2n bs)by(pose proof Catalog as((_&_&PlEnd&_) &_);lia).
exists tx,log,buf,dir,floor,fence,e;split;[exact(reached_trans _ _ _ _ _ _ Mid Env)|split;[exact(proj1(proj2 Data))|split;[exact Fence|split]]].
+rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)LocalSite));exact J.
+split.
*rewrite(proj2(Yai _ _(proj1 builder_key_checks)_ _ _ _ PreCode(eq_refl:keeps_key Ybv YhP Yaf=true)LocalSite));exact B.
*split;[exact EndB|split;[exact Floor|]].
destruct(AtMessage fence Fence RecipientSeed)as(msg&Yhl0&Named&WarmTables&Value&Origin).
pose proof(Yhkz e site bo arr pl rows n bs d tx log buf dir floor fence msg Yhl0(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor WarmTables)as(SiteGroup&Bounded).
pose proof(Yfnc e site bs pl rows n bo arr tx log buf d dir floor fence(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)Data Older Group Scan Fence SB ltac:(lia)Floor)as Registration.
assert(SenderRegion:YNM site bs tx msg fence Yhl0).
{ pose proof Data as(_&_&Dom&Byte&Globals).
destruct(YhkT e site bs pl rows n bo arr tx log buf msg fence Yhl0 _ key L Fence SenderE SenderQuery Dom Byte ltac:(apply Globals;cbn[List.In Yhh];tauto)ltac:(apply Globals;left;reflexivity)ltac:(intros x Lo Hi;apply(Older fence x Fence);lia)WarmTables Origin)as(SenderCell&Query&Owned).
exists key;eexists;exact(conj SenderCell(conj Query(YAr site bs tx msg fence Yhl0 _ Owned))). }
pose proof Origin as(a0&_&_&_&_&_&_&_&_&gas&bank&available&RegWord&BankWord&Free&Sum&Cap).
pose proof(Yg3e e site msg bs Value InBlock)as Range.
assert(EmptyEnv:Yl site msg 24=Word(n2w 0) ->Yhv site msg fence).
{ intro Zero;apply(YhkQ e site msg Yhl0 fence Fence WarmTables Value Zero Origin).
- intros a PathA TimeA;apply(Count a PathA);pose proof TimeS;lia.
- intros a u PathA Ha OrderA Vis Send MemKeep.
destruct(Hits e a u msg ToE TimeE PathA Ha OrderA Vis Send MemKeep)as(key0&Name0&Pair).
exact(YekI u key0(clock site)_(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Mid)Env)(cut_path_reaches _ _ _ _ _ PathA))Vis)Name0(Pair _)). }
split;[exact SiteGroup|split;[exact Bounded|split;[exact Registration|split;[|exact(ex_intro _ msg(ex_intro _ Yhl0(conj Named(conj WarmTables(conj(ex_intro _ gas(conj RegWord Cap))(conj SenderRegion(conj EmptyEnv Range)))))))]]]].
pose proof Group as(h0&os&fs&Hp0&_&_&BT&TxEnd&_).
pose proof(eq_trans(eq_sym Hp0)Fence)as Eq;injection Eq as<-.
pose proof Data as(_&_&Dom&Byte&Globals).
assert(Storage0:storage_before site tx h0).
{ eapply(Yeml e site bs pl rows n bo arr tx log(BuilderKeyBuffer buf)h0 storage Group Hp0 StorageLo Empty Dom).
- apply Globals;left;reflexivity.
- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
intros mv ft Warming;refine(let R:=YhkM e site bs pl rows n bo arr tx log buf h0 protected Group(GapE tx log buf Group)Hp0 LoProtected HiProtected ltac:(lia)Dom Byte _ _ _ mv ft Warming in conj(proj1 R)(conj(proj2 R)Storage0)).
-- apply Globals;cbn[List.In Yhh];tauto.
-- apply Globals;left;reflexivity.
-- intros x Lo Hi;apply(Older h0 x Hp0);lia. }
assert(InvE:forall e,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->inv e).
{ intros e EnvPath CutE;exact(Yhkx input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P At Fresh EnvPath CutE Mf Catalog Receipt Seed Sponge Cells Low Initial Ptr Gap Digits Nib). }
enough(R:(forall msg,Ya site(strlit "m")msg ->YbG site msg) /\inv site/\ ((forall e,caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->YpK e bs bo arr) ->YpK site bs bo arr) /\ exists e,caller_path Ye0 Yen e(Ydn false)m/\ lower<=clock e/\ YemM e site/\YemL e site/\forall x,watch e x ->memory site x=memory e x).
{ destruct R as(Lk&I&Rows&e&E&T&KeepE);exact(conj Lk(conj I(conj Rows(ex_intro _ e(conj E(conj T(conj(InvE e E T)KeepE))))))). }
refine(ordinary_environment_warming_frame_links start m site lower bo arr pl rows n bs cells watch(fun e h _ _ _ H x W=>conj(proj1 W)(proj2 W h H))M(Yac _ _ _ D)U P Mid ltac:(pose proof TimeS;lia)Path Cells Sponge ltac:(lia)_ _ _).
- intros e EnvPath CutE.
pose proof(InvE e EnvPath CutE)as Ie.
split;[exact Ie|].
pose proof(proj2 Ie c C)as Cat;pose proof Cat as((_&_&PlBs&_) &_).
intros row tab Member RowSlot;pose proof(YhkI e bs pl rows n bo arr c Cat row tab Member RowSlot);lia.
- intros e a mv EnvPath CutE EtoA ToA Ta Ha Limit OrderA.
destruct(Warm pre m e a mv At Initial Fresh EnvPath CutE EtoA ToA Ta Ha Limit)as((CountA&RowsA) &Recipient).
split;[exact CountA|];intros sn s1 tab R Edge Tab.
split;[exact(RowsA sn s1 tab R Edge Tab)|].
exact(YemK start e a sn s1 mv tab M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ EnvPath))EtoA Ha Limit OrderA Recipient R Edge Tab).
- intros e a u mv EnvPath CutE ToA _ Ha Bound R Send MemKeep.
destruct(Hits e a u mv EnvPath CutE ToA Ha Bound R Send MemKeep)as(key&Named&Pair).
exists key;split;[exact Named|split;[apply Pair|intros;apply Pair]].
Qed.
End Qcsm.
Module Qcsn.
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
Import QcFD QR4 Qas Qae QG QJ Qa5 QaJ Qai QU QT QQ Qah QIm QlD Qb3I Qad QHz Qiz Qcc.
Import words.
Import asm.
Import QT QJ QbY QQ Qai Qc7 Qak QG.
Import alignment.
Import QVe QaR QaJ QaX Q4l QHm Qoy Qc4 Qa5 QaM Qak.
Import Qad Qae QT QU QQ QG QJ Qak QbY QaX QVe QaR Qab QaJ Qai Qxa Qiz Qcc Qcsm QcFa Q2a Qpj QcFD QnO.
Open Scope N_scope.
  Theorem guarded_invocation_site input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylu bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygx first bo arr pl rows n bs ws u ->Ygx first bo arr pl rows n bs ws v) -> (forall pre mid e a mv,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YVo e) -> (forall pre mid e,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->YhkN e bs pl rows n bo arr bo/\YVo e/\Yg3d e bs/\YhkP e lower) ->forall sc,reached QG.entry_call start YcQ sc ->lower<=clock sc ->YPd start sc bo arr pl rows n bs ws bo/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbG sc msg).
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
End Qcsn.
Module Qcso.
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
Import QR4 Qas Qan Qae QG QJ Qa5 Qai QU QN QT QQ QIm QlD Qb3I Qad QHz Qiz Qcc.
Import words.
Import asm.
Import QT QN QJ QbY QQ Qai Qc7 Qak QG.
Import alignment.
Import QVe QaR QaX Q4l QHm Qoy Qc4 Qa5 QaM Qak.
Import Qad Qae QN QT QU QQ QG QJ QaX QVe QaR Qab Qxa Qiz QcGA Qr0 QlD.
Import Qak Qoy Qcc Qc4 Qai.
Import Qb3I Qpj QQK QbY QcGN QcGP QcGO QXx Qb3W QcGQ QHz QcGW QcF9 Qcsn QcGf QnO.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Theorem guarded_invocation_site_closed input ctxt s0 k b(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let inv:=Ylu bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory)in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->Ya b(strlit "pl")pl ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n ws+8<=w2n bs ->88<=w2n bo ->w2n bo<=w2n arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 -> (forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx first bo arr pl rows n bs ws init) -> (forall u v rv,reached QG.entry_call start Yaf u ->evaluate(Yaf,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->Ygx first bo arr pl rows n bs ws u ->Ygx first bo arr pl rows n bs ws v) -> (forall iter,lower<=clock iter ->reached QG.entry_call start YdI iter ->YzS iter/\iteration_descriptor_ceiling iter) -> (forall pre mid e a mv,reached QG.entry_call start Yaf pre ->inv pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,mid) ->caller_path Ye0 Yen e(Ydn false)mid ->lower<=clock e ->caller_path Ymc Ykj a Yen e ->caller_path Ymc Ykj a(Ydn false)mid ->lower<=clock a ->Yn a mv ->w2n mv<=w2n Yy ->warming_anchor_inputs a/\YVo e) ->forall sc,reached QG.entry_call start YcQ sc ->lower<=clock sc ->YPd start sc bo arr pl rows n bs ws bo/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n arr+128) /\ (forall msg,Ya sc(strlit "m")msg ->YbG sc msg).
Proof.
intros D start inv U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Sponge BsBo Code Init Body Spans Warm.
apply(guarded_invocation_site input ctxt s0 k b first lower bs pl rows n bo arr ws D U P Beacon TimeB Name Mf Catalog Receipt Seed Low BoLo BoArr Init Body Warm).
intros pre mid e Rpre _ Fresh Path Time.
exact(YhnS input ctxt s0 k first lower bs pl rows n bo arr ws D U P Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)Spans Mf Seed Low Sponge BsBo BoArr Code pre mid e Rpre Fresh Path Time).
Qed.
End Qcso.
Module Q84.
  Import Qc3d.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT Qag Qcc Qan QaJ QQ Qac QJ QY QN Qak Qiz.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QY Qab Qak Qac QaJ Qan Qay Qby QaD QgV QmJ Qb8 QbY QdW Qa7 Qcg QdG QeW Qcc Qiz Qp9 QXx Q2a Qpj QHn QTW Qk7 Qre QR3 QwX QHL Qt9 QFA QcHp Q2L Q9x QHG QcHv QLJ QcCj QbXy QcCW Qa5 QcI2 QkT.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QFM QN7 Qtu QwX Qcc.
Local Abbreviation RState:=(state 64 HostMemory.HostMemory).
  Theorem payment_history input ctxt s0 k lower(sc first entry:RState)bo0 arr0 pl0 rows0 n0 bsInput c0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->Yhg start(lower+1) ->reached QG.entry_call start YcQ sc ->lower+1<=clock sc ->reached QG.entry_call start YaO first ->YbT first bo0 arr0 pl0 rows0 n0 bsInput c0 ->reached QG.entry_call start Yaf entry ->lower+1<=clock entry ->count_state start entry bo0 arr0 pl0 rows0 n0 bsInput c0 ->Yipx start(clock entry) /\Ygx first bo0 arr0 pl0 rows0 n0 bsInput c0 entry.
Proof.
intros D start U P Prior scAt scTime First FirstCat At Enough State.
assert(Res:Yhqv(fun ws=>w2n YG<=w2n ws)start(lower+1)).
{ intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Prior b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhRj input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPC Yk7 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhgY input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>YhgE Yk7 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
}
rename scAt into Site;rename scTime into Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(YhqO input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YeiN input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YeiQ input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9x input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(YhnZ input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yevp input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Ygx b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPu b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&BodyGap&Spans).
destruct(Yh88 start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YXZ start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YYg input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yai _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydx Yo6=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YD bs)+52<=w2n bo).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YD bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yai _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydx Yo6=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YD bs))by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjV,b)=(None,bret) ->lower+1<=clock bret -> (Ygx b bo arr pl rows n bs ws b/\YkB b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws bret/\YkB bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaO b YjV b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y4Q input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YJ _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YJ _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached Ylt b Yju h ->evaluate(YgI,h)=(None,hret) ->lower+1<=clock hret -> (Ygx b bo arr pl rows n bs ws h/\YkB h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Ygx b bo arr pl rows n bs ws hret/\YkB hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yju h YgI h).
{ change(reached(Seq YgI YhV)h YgI h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y4Q input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YJ _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yet YfC)init ->lower+1<=clock init ->Ygx b bo arr pl rows n bs ws init/\YkB init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhqe input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yew4 b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(InitC:forall init,reached QG.entry_call start(Seq Yet YfC)init ->Ygx b bo arr pl rows n bs ws init/\YkB init bs bo)by(intros init R;pose proof(JointAt init R(Yew1 start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:YhqP start(clock entry)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(Yfo start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yaf x ->lower+1<=clock x ->Ygx b bo arr pl rows n bs ws x/\YkB x bs bo).
{ intros x Rx Tx.
exact(Yew3 start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(RetAt:YewB start(clock entry)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
split;[exact(conj KW RetAt)|].
pose proof(Yfo start first b(proj1 M)First Rb)as Eb;subst first.
destruct(YiqF b bo arr pl rows n bs ws bo0 arr0 pl0 rows0 n0 bsInput c0 Cat FirstCat)as(Ebs&Earr).
subst bsInput arr0.
assert(Ebo:bo=bo0).
{ destruct Cat as(_& (i&h&key&j&owner&tab&_&_&_&_&_&_&_&_& (N1&_) &_) &_).
destruct FirstCat as(_& (i' &h' &key' &j' &owner' &tab' &_&_&_&_&_&_&_&_& (N2&_) &_) &_).
rewrite N1 in N2;now injection N2. }
subst bo0.
destruct(StateAt entry At Enough)as((Map&_&Value&Layout) &_).
destruct State as(((Current&_) &_) &Zero0).
split;[exact Map|split;[split|exact(conj Value Layout)]].
- exact(YPu entry bo arr pl0 rows0 n0 bs c0 _ Current Zero0).
- intros c ->;exact Current.
Qed.
End Q84.
Module Qcsp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 Qel Qeu Qq7 QJ Qae Qab QN QT Qln QZ7 Qwr QzH QuD QCd.
Open Scope N_scope.
Import Qat.
Import Qiz.
Import QbO Qa8 Qau QaT QeN Qb2 Q2B QcA Qeu QBs Q3i.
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
Import QeL QJ SiteTracker QN QT Qae.
Import QbY Qc7 Qgn QaM Qab QXc.
Import QaP.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qat Qau QBs QDo Q3h QpL QUk QSr Qo0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YjLp(s:S)dir parts records zones index(b:word 64)(len:N):Prop:=exists hp,Yn s hp/\(YeK s hp dir parts records zones b len \/YV index b len).
  Theorem YjLq start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs(s:S)hp:let V:=Yh6 raw rdata rcap stable sdata scap in Yn s hp ->YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->exists dir parts records zones index,YcW s hp dir parts records zones/\ (forall b len,V b len ->YcL parts records zones b len) /\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) /\YaD s hp index/\Yav V index/\ (forall b len,YjLp s dir parts records zones index b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ YuN s bs(fun items=>forall r,List.In r items ->Yav(YjLp s dir parts records zones index)r).
Proof.
intros V H(_&h&_&At&_).
pose proof At as(Hh&Cat&_&_&_&_&_&_& (_&_&Ix& (dir&parts&records&zones&buf&floor&W&Prot)) &_).
assert(h=hp)by(unfold Yn in H,Hh;rewrite H in Hh;now injection Hh);subst h.
pose proof W as(Dir&Views&Addr& (Fl&_) &_).
pose proof Cat as(_&_& (h&log&buf0&items&r&H0&_&_&_&_&_&Bind& (Items&_) &_&_&Nm&_&Low&Ready&Peers&_) &_).
assert(h=hp)by(unfold Yn in H,H0;rewrite H in H0;now injection H0);subst h.
exists dir,parts,records,zones,r.
split;[exact Dir|split;[exact Prot|split;[exact Nm|split;[exact Ready|split;[exact(Ix r Nm Ready)|]]]]].
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Lists.
split.
- intros b len(h&H1&Pc);assert(h=hp)by(unfold Yn in H,H1;rewrite H in H1;now injection H1);subst h.
destruct Pc as[Pc|Sg].
+pose proof(Yvv s hp dir parts records zones floor Lists Addr b len Pc)as Lo.
split;[lia|split;[|exact(proj1(YeDR s hp dir parts records zones(w2n hp)Dir(N.le_refl _))b len Pc)]].
destruct Pc as[T|[(_& ->)|(ad&j&_&_& ->)]];[exact(YjKm _ _ _ _ _ _ T)|lia|lia].
+pose proof Ready as(Base&_&Wide&Content).
destruct(YhM s hp _ _ _ _ Content Base Wide b len Sg)as(_&X2&X3).
pose proof(proj1(Ydo s hp r b len Ready Sg));split;[lia|split;assumption].
- intros top xs Slots Rx.
assert(E:xs=items)by exact(Yvu s top hp bs _ xs items Slots Bind Rx(fun q I=>proj1(Items q I))).
subst xs;intros q In b len k m(h&H1&Pc)Sg.
assert(h=hp)by(unfold Yn in H,H1;rewrite H in H1;now injection H1);subst h.
destruct Pc as[Pc|Sr].
+destruct(proj1 Views items Bind(fun p I=>proj1(Items p I))q In k m Sg)as(C1&C2&C3).
exact(YCS s hp dir parts records zones k m Lists C1 C2 C3 b len Pc).
+pose proof(Peers k m b len(or_intror(or_intror(ex_intro _ q(conj In Sg))))Sr);unfold YU in*;lia.
Qed.
End Qcsp.
Module Q9S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 Qel Qq7 QJ Qae Qab QQ QN QT Qln QaK QST QkK QZ7 Qwr QzH QcsF Qcsp.
Open Scope N_scope.
Import Qat Qcc.
Import Qiz.
Import Qa8 Qau QaT Qbh Qbl QeN Qb2 Q2B QcA Qcy QBs Q3i Qhj.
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
Import QeL QJ SiteTracker QQ QN QT Qae.
Import QbY Qc7 Qgn QaM Qab QXc.
Import QaP.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qat Qau Qct QBs QDo Q3h QUk QSr QcsF QsH QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YjLr(t:S)(bs arr tx msg:word 64)(V:word 64->N->Prop):Prop:=forall hp w item,Yn t hp ->Yb0 t hp w item ->forall b len,YV item b len ->w2n arr+128<=w2n b -> (forall p k,V p k ->YU p k b len) /\ forall r,YjKe t bs tx msg r ->forall q k,YV r q k ->YU b len q k.
  Theorem YjLs(en t:S)hp top bs pl rows n bo arr c tx msg fence first owns dir parts records zones index(V:word 64->N->Prop):mapped en ->memaddrs t=memaddrs en ->be t=be en ->Yn en hp ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals en)(Yag false) ->YcW en hp dir parts records zones -> (forall b len,V b len ->YcL parts records zones b len) ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yq index)) ->YaD en hp index ->Yav V index -> (forall b len a,YjLp en dir parts records zones index b len ->YC b len a ->memory t a=memory en a) -> (forall b len,V b len ->w2n bo+88<=w2n b) -> (forall b len,V b len ->owns b len) ->owns bo(Ydl bo arr) -> (forall b len,YjLp en dir parts records zones index b len ->owns b len) ->Y7 t bs tx msg fence first owns ->YbT t bo arr pl rows n bs c ->YjLr t bs arr tx msg V ->YjKg t bs bo arr c V tx msg.
Proof.
intros Men Dom Byte Hen Htop Grow NameD NameI Den Prot NmE ReadyE IxV Words VLow VOwn RecOwn XOwn Own Cat Cache h Hh.
assert(h=top)by(unfold Yn in Hh,Htop;rewrite Hh in Htop;now injection Htop);subst h.
pose proof Own as(h0&old&fresh&warm&H0&Al&Lim&_&_&_&_&_&_&_&Ro&Rf&Rw& (Items&Pairs) &_&Fit).
assert(h0=top)by(unfold Yn in H0,Htop;rewrite H0 in Htop;now injection Htop);subst h0.
assert(InX:forall b len,YeK en hp dir parts records zones b len \/YV index b len ->YjLp en dir parts records zones index b len)by(intros b len I;exists hp;exact(conj Hen I)).
assert(Dt:YcW t top dir parts records zones).
{ refine(Yp7 en t hp top dir parts parts records zones Den Men Dom Byte Htop Grow(or_introl eq_refl)NameD _).
intros b len Pc a A;exact(Words b len a(InX b len(or_introl Pc))A). }
assert(ReadyT:YaD t top index).
{ refine(Q7O.ready_frame en t hp top index ReadyE Grow Dom Byte _).
intros b len a Sg A;exact(Words b len a(InX b len(or_intror Sg))A). }
assert(NmT:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq index)))by(rewrite NameI;exact NmE).
assert(IxSame:forall r,FLOOKUP(globals t)(Yag false)=Some(ValWord(Yq r)) ->YaD t top r ->r=index).
{ intros r N1 Ready;apply(Ya9 t top top r index);[now apply YaQ|now apply YaQ|].
rewrite NmT in N1;now injection N1. }
assert(Old:forall h xs,List.Forall2(YaV t bs)(block_rows++[YaJ])xs -> (forall r,List.In r xs ->Ybi t h r) ->xs=old).
{ intros h xs Bind Ready;refine(Ywq t h top bs _ xs old Bind Ro Ready _).
intros q Q;exact(proj1(Items q ltac:(apply in_or_app;left;apply in_or_app;now left))). }
assert(Row:forall r,YjKe t bs tx msg r ->List.In r((old++fresh)++warm)).
{ intros r(h&xs&ys&zs&Hh1&Bx&By&Bz&Rr&In).
assert(xs=old)by(apply(Old h xs Bx);intros q Q;apply Rr;apply in_or_app;left;apply in_or_app;now left).
assert(ys=fresh).
{ refine(Ywq t h top tx _ ys fresh By Rf _ _);intros q Q;[apply Rr|refine(proj1(Items q _))];apply in_or_app;left;apply in_or_app;now right. }
assert(zs=warm).
{ refine(Ywq t h top msg _ zs warm Bz Rw _ _);intros q Q;[apply Rr|refine(proj1(Items q _))];apply in_or_app;now right. }
subst xs ys zs;exact In. }
assert(FromOwn:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n top/\ forall r,YjKe t bs tx msg r ->forall q k,YV r q k ->YU b len q k).
{ intros b len O;destruct(Fit b len O)as(X1&X2&X3);split;[exact X1|split;[exact X2|split;[exact X3|]]].
intros r Rr q k Sq;exact(proj2(Items r(Row r Rr))b len q k O Sq). }
assert(Back:forall ps zs b len,YeK t top dir ps(Yt6 t top dir)zs b len ->owns b len).
{ intros ps zs b len Pc;apply XOwn,InX;left.
refine(YwP en t hp top dir parts parts records zones Den _ b len(YH0 _ _ _ _ _ _ _ _ _ _ Dt Pc)).
intros p k Pk a A;exact(Words p k a(InX p k(or_introl Pk))A). }
pose proof Cat as(_&_&_&hw&dw&pw&rw&zw&bufw&fw&DirW&Views&AddrW&RangeW&BufW&KeyEndW&Pr1&Pr2&Pr3&Pr4).
pose proof(proj1 DirW)as Hw;assert(hw=top)by(unfold Yn in Hw,Htop;rewrite Hw in Htop;now injection Htop);subst hw.
assert(dw=dir)by(pose proof(proj1(proj2 DirW))as E1;pose proof(proj1(proj2 Dt))as E2;rewrite E1 in E2;now injection E2);subst dw.
split;[|split].
- split;[exact VLow|split;[|split]].
+intros h xs Bind Ready r In b k q l Vb Sg.
rewrite(Old h xs Bind(fun q Q=>YaQ t h q(Ready q Q)))in In.
exact(proj2(Items r ltac:(apply in_or_app;left;apply in_or_app;now left))b k q l(VOwn b k Vb)Sg).
+intros r N1 Ready;rewrite(IxSame r N1 Ready);exact IxV.
+destruct(YjJs t top dir pw rw zw parts records zones V DirW Dt)as(J&JV&JP).
{ intros b len In;exact(Fit b len(VOwn b len In)). }
{ exact Prot. }
exists dir,(joined_parts pw V),(Yt6 t top dir),(YjJq zw V),bufw,fw;split;[|exact JV].
split;[exact J|split;[split|split]].
*intros its Bind Ready r In b len Sg;exact(JP b len(proj1 Views its Bind Ready r In b len Sg)).
*intros r N1 Ready b len Sg;exact(JP b len(proj2 Views r N1 Ready b len Sg)).
*destruct AddrW as(Q1&Q2&Q3);split;[exact Q1|split].
-- intros ad A;exact(Q2 ad(A _ _ _ DirW)).
-- intros ad k b len A((q&r&J0&L&U) &_);specialize(Q3 ad k q r(A _ _ _ DirW)J0);lia.
*exact(conj RangeW(conj BufW(conj KeyEndW(conj(JP _ _ Pr1)(conj(JP _ _ Pr2)(conj(JP _ _ Pr3)(JP _ _ Pr4))))))).
- intros w item Lv b len Sg Hb;exact(proj1(Cache top w item Htop Lv b len Sg Hb)).
- intros b len[R|[(-> & ->)|[(d&ps&zs&N1&Pc)|[(r&N1&Ready&Sg)|(w&item&Lv&Sg&Hb)]]]].
+exact(FromOwn b len(VOwn b len R)).
+exact(FromOwn _ _ RecOwn).
+assert(d=dir)by(rewrite(proj1(proj2 Dt))in N1;now injection N1);subst d.
exact(FromOwn b len(Back ps zs b len Pc)).
+rewrite(IxSame r N1 Ready)in Sg;exact(FromOwn b len(XOwn b len(InX b len(or_intror Sg)))).
+pose proof Lv as(_&_&_&_& (Base&_&Wide&Content)).
destruct(YhM t top _ _ _ _ Content Base Wide b len Sg)as(X1&X2&X3).
split;[exact X1|split;[exact X2|split;[exact X3|exact(proj2(Cache top w item Htop Lv b len Sg Hb))]]].
Qed.
End Q9S.
Module QV6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qai Qab Qan QQ QG QN QT Qaf Qac Qay Qln QuD QfQ Qdl Qxa.
Open Scope N_scope.
Import Qat QZ.
Import Qiz.
Import Qa8 Qau QaT Q2B QBs QGi Q3i Qhj.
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
Import Qaf Qah QeL QJ SiteTracker QU QG QQ QN QT Qai Qae.
Import QZ Qan QbY Qac Qc7 Qgn QaM Qab QXc.
Import QGi QaP.
Import QY1 ProtectedGlobal Qbv.
Import HostMemory.
Import Q15 Q3u Qat Qau QBs QDo Q3h.
Import QaC Qas QHR Qkf QbM Qbs Q2h QTy Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qdv Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import panLang.
Open Scope N_scope.
Import Q44 Q5b QEm Q42 Q1N Q4C QVJ Qdu QIg.
Import panLang.
Open Scope N_scope.
Import alignment.
Import Q5u QzG Qp9 Qd8.
Import panLang.
Import Q5R Q4Z.
Import panLang.
Import Q3J QFk QyC QQA QS2 QTc QhP QcO Qmq Qpf QU4 QlD QRo QGB QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL QZp QCd QcsU QcsV Qa5 QSq.
Import alist.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YUo(bs pl rows n bo arr tx log buf fence first env key:word 64) (V:word 64->N->Prop) (b:word 64)(len:N):= (((YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/(b=bo/\len=Ydl bo arr)) \/V b len) \/ (b=(env+n2w 32)%w/\len=24)) \/(b=key/\len=24).
Definition fee_kept(env fee p:word 64)(v:word_lab 64):=p=(env+n2w 32)%w/\v=Word fee.
  Theorem YjLt input ctxt s0 k lower en site ls ret packet env fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs:let V:=Yh6 raw rdata rcap stable sdata scap in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->QrY.Ydk start pl ->w2n(YD bs)+52<=w2n bo ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->Yipz start en site bo arr pl rows n bs c ->Y2J site ->YHo site ->FLOOKUP(globals site)(strlit "be")=Some(ValWord env) ->Yl site env 32=Word fee ->3<=rcap ->3<=scap ->YjLJ site bs bo raw rdata rn rcap stable sdata sn scap rcs -> (forall tx,FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->forall b len,V b len ->w2n b+len<=w2n tx) ->exists key tx log buf dir floor msg ptr fence first,YJo start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first(YUo bs pl rows n bo arr tx log buf fence first env key V) (fee_kept env fee).
Proof.
intros V D start U P PlLow CodeBo At Enter Run Cut(Inv& ((tx&log&buf&dir&floor&fence&e&ToE&ToSite&Fence&J&B&Buf&Floor&Group&Scan&Seed&Install&msg&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position) &_&_)Reserve FeeLinks Be Fee RCap SCap Held Early.
set(entry:=set_locals ls(dec_clock site))in*.
destruct(Install msg first Warm)as(Tables&Cold&Storage0).
destruct(Position env Be)as(EnvEnd&EnvKey&EnvLog);specialize(EnvLog log J).
pose proof Held as(hp&H&SlotR&SlotS&FitR&FitS&Heads&Tail&VLow&VRows&Rcs).
pose proof(proj2 Inv c eq_refl)as Cat.
pose proof Cat as((Bs&PlLo&PlBs&_) & (idx&Jn) &_).
pose proof Jn as(ho&key0&log0&hdr&tab0&_&_&Jl&Jcap&_&_&_&BoArr&_).
pose proof(YhqK site bs tx msg fence first _(YD bs)bo arr ltac:(lia)ltac:(lia)Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L _]];auto).
assert(Fields:YhqI site bo arr pl rows n bs c msg ptr tx log buf dir floor fence first)by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(YhqJ input ctxt s0 k lower bo arr pl rows n bs c site ls ret(ValWord packet)msg ptr tx log buf dir floor fence first D U P At Enter Run Cut Inv Fields)as Layout.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yepz entry bo arr pl rows n bs c msg ptr tx log buf dir floor fence first(YeYQ _ _ _ _ _ _ _ site entry(path_mapped _ _ _ _ M At)eq_refl Inv)Layout)as(Names&Bounds).
destruct Reserve as(bs0&tx0&msg0&f0&ft0&key&Bs0&Ts0&Msg0&Sender&SendCell& (KeyAl&X&RunX&KeyX)).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BsTx&TxFence&FenceMsg&MsgFirst&FirstTop&_&Ts&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as<-.
specialize(Early tx Ts).
pose proof Bounds as(G1&G2&G3&G4&G5).
assert(SpPl:w2n YG<=w2n pl)by exact(proj1 PlLow).
destruct(FeeLinks bs tx log Bs Ts J ltac:(lia)ltac:(lia))as(Links&_).
pose proof(proj1(Links bs tx Bs Ts))as After.
assert(VSize:forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx).
{ intros b len In;pose proof(VLow b len In);pose proof(Early b len In).
split;[lia|split;[|assumption]].
destruct In as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
  pose proof(YjLI site bs tx msg fence first _ V Tables Warm After VRows VSize)as T1.
assert(EnvOff:w2n(env+n2w 32)%w+24<=w2n arr+128)by lia.
pose proof(YjLG site bs tx msg fence first _(YD bs) (Ydl(YD bs)arr) (env+n2w 32)%w 24 T1 ltac:(left;right;split;reflexivity)ltac:(lia)ltac:(unfold Ydl;lia)ltac:(lia))as T2.
pose proof(YjLH site bs tx msg fence first f0 ft0 _ X key 24 T2 RunX KeyX)as T3.
pose proof(YjLG site bs tx msg fence first _(YD bs) (Ydl(YD bs)arr)bo(Ydl bo arr)T3 ltac:(left;left;left;right;split;reflexivity)ltac:(lia)ltac:(unfold Ydl;lia)ltac:(unfold Ydl;lia))as T4.
set(owns:=YUo bs pl rows n bo arr tx log buf fence first env key V).
assert(Full:YaW site bs tx msg fence first owns).
{ refine(YjLF site bs tx msg fence first _ owns T4 _).
intros b len[[[[O|O]|O]|O]|O].
- left;left;left;left;left;exact O.
- right;exact O.
- left;left;left;right;exact O.
- left;left;right;exact O.
- left;right;exact O. }
destruct(Yza entry ret(ValWord packet) (YJ _ _(proj1 M)_ _ At)Run)as(out&Eout&Hout&_);injection Eout as<-.
change(Yn site packet)in Hout.
assert(hp=packet)by(unfold Yn in Hout,H;rewrite Hout in H;injection H as E;exact(eq_sym E));subst hp.
assert(ht=packet)by(unfold Yn in Hout,Hht;rewrite Hout in Hht;injection Hht as E;exact(eq_sym E));subst ht.
pose proof Layout as(_&_&_&_&Geo&_).
destruct Geo as[GBuf GOrder GKeyEnd GBase GAlign GHigh GFloor].
assert(Raw:V raw 24)by(left;auto).
assert(Sta:V stable 24)by(right;right;left;auto).
exists key,tx,log,buf,dir,floor,msg,ptr,fence,first.
split;[exact Layout|].
split;[exact(conj Sender(conj SendCell(conj KeyAl(or_intror(conj eq_refl eq_refl)))))|].
split.
{ split;[intros b len O;do 4 left;exact O|].
split;[left;left;left;right;split;reflexivity|].
split;[intros b len In;split;[left;left;right;exact In|exact(VLow b len In)]|].
split;[pose proof(Early raw 24 Raw);lia|split;[pose proof(Early stable 24 Sta);lia|]].
intros p v(-> &_);lia. }
split.
{ split;[exact Full|split;[exact Cold|split;[exact Storage0|split;[exact Seed|split;[exact Warm|split;[exact SenderRegion|split;[exact Empty|split;[exact Dest|exact Safe]]]]]]]]. }
split;[exact(conj Links(conj Inv(conj Names B)))|].
split.
{ split;[exact SlotR|split;[exact SlotS|split;[exact Rcs|split;[exact FitR|split;[exact FitS|split;[exact Heads|split;[exact Tail|]]]]]]].
intros p v(-> & ->);exact Fee. }
split;[lia|split;[exact Bounds|split;[lia|split;[exact GOrder|split;[exact GBase|split;[exact GAlign|split;[exact GHigh|split;[exact PlLow|split;[lia|]]]]]]]]].
intros p v(-> &_);exists(env+n2w 32)%w,24;split;[left;right;split;reflexivity|split;[unfold YC;lia|split;[exact EnvLog|exact EnvKey]]].
Qed.
End QV6.
Module Qcsq.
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
Import Q9x QgF QZ Qag Qbx Qaw QFA QbXP Qah QaJ QbXu QQ Qai QJ QchE Qre QY QN QG Qak Q2L QHG Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzM QSq QdB Qq7 QJ Qaw QaJ Qai Qab QQ QG QN QT Qac Qag Qay Qln QuD Qxa QZ.
Import Qiz.
Import Qa8 Qau QaT Q2B QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QJ SiteTracker QG QQ QN QT QY Qaw Qai.
Import QZ QgF Qag QbY Qak Qac Qc7 Qgn QaM Qab QXc.
Import QaP Qkp.
Import QY1 ProtectedGlobal Qbv.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qau QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy QnN Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm QVJ Qdu QIg Q5u QzG Qp9 Q5R Q4Z Q3J QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QFM QGB QFA QJ5 Q3D QYS QSr QZ7 Qre QEA QZp QCd QcsU QJb Qa5 QSq.
Import alist.
Import QR3.
Import words alignment.
Import QdB Qah Qai QQ QG QN QJ QY QaT Qau Qay Qas QZ Qab Qac QcX QaP Qaw QT QaJ.
Import QaM ProtectedGlobal Qak QEm Qbx.
Import Qkp QHm Qiz Qp9 Qpj QbY QgF Qag.
Import extra.
Import SiteTracker QbL.
Import Qag QqP Qaw Qah QaJ QZ Qab Qiz QaM Qa5 Qbv Qas QG QN QT QJ QQ Qac QY.
Import QHm Qak Qai Qpj QbY QgF.
Import QcsV QuD QcsY QCd QEA QV6 QcsX Q2L QFM QzG QzM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjLu start low high:low<=high ->YB(F:=HostMemory.HostMemory)QG.entry_call start low ->YA QG.entry_call start low ->YB QG.entry_call start high/\YA QG.entry_call start high.
Proof.
intros Le U P;split.
- unfold YB in*;intros;eapply U;eauto;lia.
- unfold YA in*;intros;eapply P;eauto;lia.
Qed.
  Theorem YjLv input ctxt s0 k lower en q u key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->lower<=clock en ->reached Yaf en q u ->Yipx start lower ->Yipy en u -> (forall env,FLOOKUP(globals u)(strlit "be")=Some(ValWord env) ->Yl u env 32=Word key) ->forall bs,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->w2n key+27<=w2n bs+80.
Proof.
intros D start U Pv En Cut Reach(KW&Ret)Keep Eval bs Bs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YewE input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(initial&Init&ToEn&_&Words).
pose proof(Yay _ _ _ _ ToEn)as Te.
destruct(YgP5 input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdH _ _ _ _ _ Route)as ToInit;pose proof(Yay _ _ _ _ ToInit)as Ti.
destruct(YXZ start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tb.
destruct(YYg input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&_).
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached Ylt b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros here t R;rewrite(proj2(Yai _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Yn6 Ylt=true)R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
assert(KeepBo:forall q t,reached Ylt b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros here t R;rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Yn6 Ylt=true)R));exact BoB. }
destruct(YgNu input ctxt s0 k before lower D U Pv ltac:(lia)Rbefore)as(st&raw&env&hdr&Rst&Raw&_&_&EnvName&RawKey&_).
pose proof(reached_trans _ _ _ _ _ _ ToInit ToEn)as ToEntry.
pose proof(reached_trans _ _ _ _ _ _ ToB ToEntry)as Exec.
pose proof(reached_trans _ _ _ _ _ _ ToEntry Reach)as FromFirst.
rewrite Be in EnvName;injection EnvName as<-.
pose proof(KeepBe _ _ FromFirst)as Name.
pose proof(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _)))as Kloop.
pose proof(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit)Room)as Kentry.
pose proof(Eval be Name)as Cell.
rewrite(Keep be(KeepBe _ _ ToEntry))in Cell.
unfold Yl in Cell;rewrite Kentry,Kloop,Mfirst,RawKey in Cell;injection Cell as<-.
pose proof(Yips input ctxt s0 k before st raw q u bs D Rbefore Rst Raw(reached_trans _ _ _ _ _ _ Exec Reach)Bs)as End;lia.
Qed.
  Theorem YjLw input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->lower<=clock en ->Yipx start(clock en) ->exists env fee,memory en(env+n2w 32)%w=Word fee/\ (forall q t,reached Yaf en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord env)) /\ forall q u bs,reached Yaf en q u ->Yipy en u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->forall owns,credited bs owns fee.
Proof.
intros D start U P At Time Hist.
destruct(YjLu start lower(clock en)Time U P)as(U' &P').
destruct(YhqR input ctxt s0 k(clock en)en D U' P' (proj2 Hist) (proj1 Hist)At(N.le_refl _))as(env&bo&fee&Cell&Low&_&_&Names).
exists env,fee;split;[exact Cell|split;[intros q t R;exact(proj1(Names q t R))|]].
intros q u bs R Keep Bs owns;left.
split;[change(2701132496<=w2n fee)in Low;lia|].
refine(YjLv input ctxt s0 k(clock en)en q u fee D U' P' At(N.le_refl _)R Hist Keep _ bs Bs).
intros env' Name;pose proof(proj1(Names q u R))as N;rewrite Name in N;injection N as ->.
rewrite(Keep env(proj1(Names Yaf en(reached_root _ _))));exact Cell.
Qed.
  Theorem YjLx input ctxt s0 k lower b en site ls ret packet env fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs:let V:=Yh6 raw rdata rcap stable sdata scap in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->QrY.Ydk start pl ->w2n(YD bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n c+8<=w2n bs ->mapped b ->Yob start b bo arr ->Yl b bo 32=Word rcs ->w2n rcs<=w2n raw ->w2n arr<=w2n stable ->reached QG.entry_call start Yaf en ->Ygx b bo arr pl rows n bs c en ->3<=rcap ->3<=scap ->YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs en ->reached Yaf en YcQ site -> (exists e,Y03 start site e(lower+1)) ->Y2J site ->Yipz start en site bo arr pl rows n bs c ->YHo site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->FLOOKUP(globals site)(strlit "be")=Some(ValWord env) ->Yl site env 32=Word fee ->exists key tx log buf dir floor msg ptr fence first,YJo start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first(YUo bs pl rows n bo arr tx log buf fence first env key V) (fee_kept env fee).
Proof.
intros V D start U P LowPl CodeBo Bo Low Mb Seed Rcs RawLo StLo At(_&Inv&Word24&RowsEn)RCap SCap Ready Hit(e&Route)Reserve Fee FeeLinks Enter Body Tr Be FeeCell.
pose proof LowPl as(Sponge&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof Inv as((oh&sk&block&ref&_&_&_&BoArr&_) &Cats).
pose proof(proj1(Cats c eq_refl))as Front.
assert(PlBs:w2n pl<=w2n bs)by(destruct Front as(_&_&PB&_);lia).
pose proof Route as(pre&mid&PreAt&Fresh&ToE&ToSite&Te&Heap&Frame&Keep).
assert(PreSite:reached Yaf pre YcQ site).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjLa start en pre site M At PreAt Hit PreSite)as<-.
pose proof Ready as(_&hp&Lim&Vat&_).
pose proof Vat as(Hp&_).
assert(Room:forall b0 len,V b0 len ->88<=w2n b0/\24<=len/\w2n b0+len<=w2n hp).
{ intros b0 len O;pose proof(YjJ4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b0 len Vat O).
destruct Vat as(_&_&_&_&_&_&_&_& (VLow&_) &_);pose proof(VLow b0 len O).
split;[lia|split;[|assumption]].
destruct O as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];lia. }
destruct(YjLV input ctxt s0 k b en mid e lower bs pl rows n bo arr c raw rdata rn rcap stable sdata sn scap rcs D U P At Fresh ToE ltac:(lia)Mb Seed Rcs RawLo Low ltac:(lia)Bo ltac:(lia)StLo ltac:(lia)CodeBo Inv Word24 RowsEn(ex_intro _ hp(conj Hp Room)) (YjLK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready))as(tx&log&buf&_&TsE&Early&Layout&HeldE).
pose proof(YjLP start site e(lower+1)bs pl rows n bo arr tx log buf raw rdata rn rcap stable sdata sn scap rcs Route ltac:(lia)Bo Layout HeldE)as HeldS.
refine(YjLt input ctxt s0 k lower en site ls ret packet env fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs D U P LowPl CodeBo Site Enter Body Tr Fee Reserve FeeLinks Be FeeCell RCap SCap HeldS _).
intros ts Ts b0 len O.
destruct Frame as(_&_&_&_&Keys).
rewrite(Keys(strlit "ts")(or_introl eq_refl)),TsE in Ts;injection Ts as<-;exact(Early b0 len O).
Qed.
  End Qcsq.
Module Q74.
Import QcsS.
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
Import QJ QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzM QdB Qq7 QJ Qaa Qab QG QN QT Qay Qln QuD Qxa Qat.
Import Qiz.
Import Qa8 Qau QaT Q2B QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QU QG QN QT.
Import Qaa QbY Qc7 Qgn QaM Qab QXc.
Import QaZ QaP.
Import QY1 ProtectedGlobal Qbv.
Import HostMemory.
Import Q15 Q3u Qat Qau QBs QDo Q3h.
Import QaC Qas QHR QaE QbM Qbs Q2h QTy QnN Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm QVJ Qdu QIg Q5u Q5R Q4Z QcD Q3J QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QcsT QEA QZp QCd QcsU Qa5.
Import alist.
Import words alignment.
Import QdB QG QN QJ QaT Qau Qat Qay Qas Qaa Qab QU QaP QT.
Import QaM ProtectedGlobal QEm.
Import QHm Qiz QbY.
Import extra.
Import SiteTracker QbL.
Import QqP QU Qab Qiz QaM Qa5 Qbv Qas QG QN QT QJ.
Import QHm QbY.
Import QcsV QuD QCd QcsX QzM QEA QV6 Qcsq QSr Qwr QYS QaC.
Import FunctionalExtensionality PropExtensionality.
Import QcD Qau Qj5 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition region:=word 64->N->Prop.
Definition protected_regions(base:region)(extras:list region):region:=fun b len=>base b len \/exists X,List.In X extras/\X b len.
  Definition YjLy(bs pl log msg a:word 64):Prop:=w2n pl<=w2n a/\(w2n a+8<=w2n bs \/w2n bs+80<=w2n a) /\~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg.
  Definition message_writers(start:S)lower(bo arr pl rows n bs c tx log buf dir:word 64)(floor:N)(msg ptr fence first:word 64):Prop:=forall(extras:list region)(watch:word 64->Prop),let owns:=protected_regions(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)extras in(forall a,watch a ->(exists b len,owns b len/\YC b len a) /\YjLy bs pl log msg a) -> (sourceBase<=w2n ptr ->YjL3 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch) /\ YjL5 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch/\ YjL6 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch.
  Definition YjLz(start:S)(bs pl log tx a:word 64):Prop:= (w2n pl<=w2n a \/(QrY.Ydk start a/\w2n a+16<=w2n pl)) /\ (w2n a+8<=w2n bs \/w2n log+YP<=w2n a) /\~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n tx.
  Definition YjM0(site:S)(a:word 64):Prop:=forall world item,Yaz site world item ->forall b len,YV item b len ->YU a 8 b len.
  Definition message_site(start site:S)lower(msg:word 64):Prop:=reached QG.entry_call start YcQ site/\lower+1<=clock site/\ exists ls,QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One/\ Ya(set_locals ls(dec_clock site))(strlit "msg")msg.
  Definition writer_piece(start site:S)(base:word 64->N->Prop)(bs log tx b:word 64)(len:N):Prop:= (24<=len/\((w2n log+YP<=w2n b/\w2n b+len<=w2n tx) \/(QrY.Ydk start b/\w2n b+len<=w2n bs))) /\ (exists b0 len0,base b0 len0/\w2n b0<=w2n b/\w2n b+len<=w2n b0+len0) /\ forall world item,Yaz site world item ->forall c k,YV item c k ->YU b len c k.
Definition writer_watch(start site:S)(base:word 64->N->Prop)(bs log tx:word 64)(watch:word 64->Prop):=forall a,watch a ->exists b len,writer_piece start site base bs log tx b len/\YC b len a.
Definition YjM1(start site:S)lower(bo arr pl rows n bs c tx log buf dir:word 64)(floor:N)(msg ptr fence first:word 64):Prop:=message_site start site lower msg ->forall(extras:list region)(watch:word 64->Prop),let owns:=protected_regions(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)extras in writer_watch start site owns bs log tx watch -> (forall a,watch a ->(exists b len,owns b len/\YC b len a) /\YjLz start bs pl log tx a/\YjM0 site a) -> (sourceBase<=w2n ptr ->YjL3 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch) /\ YjL5 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch/\ YjL6 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch.
Lemma region_same(one two:region):(forall b len,one b len<->two b len) ->one=two.
Proof.
intro H;apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;exact(H b len).
Qed.
      Theorem YjM2 start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first(owns:region)(watch:word 64->Prop):YjM1 start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first ->message_site start site lower msg -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->writer_watch start site owns bs log tx watch -> (forall a,watch a ->(exists b len,owns b len/\YC b len a) /\YjLz start bs pl log tx a/\YjM0 site a) -> (sourceBase<=w2n ptr ->YjL3 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch) /\ YjL5 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch/\ YjL6 start lower bo arr pl rows n bs c msg tx log buf dir floor fence first owns watch.
Proof.
intros W At Cover Regions Quiet.
assert(E:protected_regions(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)[owns]=owns).
{ apply region_same;intros b len;split;[intros[O|(X& [<-|[]] &O)];auto|intro O;right;exists owns;split;[now left|exact O]]. }
pose proof(W At[owns]watch)as H;cbv zeta in H;rewrite E in H;exact(H Regions Quiet).
Qed.
  Theorem YjM3 start lower site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held:w2n pl+64<=w2n bs ->w2n raw+24<=w2n tx ->w2n stable+24<=w2n tx -> (forall a v,held a v ->w2n a+8<=w2n tx) ->YJo start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->message_site start site lower msg ->(forall a,Y5Y pl bo raw stable held a ->YjM0 site a) ->writer_watch start site owns bs log tx(Y5Y pl bo raw stable held) ->YjM1 start site lower bo arr pl rows n bs c tx log buf dir floor msg ptr fence first ->YjL8 start lower bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held.
Proof.
intros PlBs Rtx Stx Htx(_&_& (Cover&Rec&Vs&RawTop&StTop&HeldTop) & (Tables&_) &_&_&Order)At Away Regions W.
pose proof Order as(MsgP&Geo&KeyBo&KeyTx&_&_&_&_&_&HeldAt).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BT&TF&FM&_).
refine(YjM2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W At Cover Regions _).
intros a Wa.
assert(Fits:w2n pl<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ refine(YjL7 bo arr pl rows n bs raw stable tx log buf floor msg fence first owns held Geo KeyTx KeyBo PlBs _ Cover Rec _ _ a Wa).
- lia.
- intros l[-> | ->];[assert(In:Yh6 raw rdata rcap stable sdata scap raw 24)by(left;auto)|assert(In:Yh6 raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto)];destruct(Vs _ _ In);auto.
- intros p v H;split;[exact(HeldAt p v H)|exact(HeldTop p v H)]. }
destruct Fits as(F1&F2&F3&F4&F5).
split;[exact F2|split;[|exact(Away a Wa)]];split;[left;exact F1|].
enough(GoalBand: (w2n a+8<=w2n bs \/w2n log+YP<=w2n a) /\w2n a+8<=w2n tx)by exact(conj(proj1 GoalBand)(conj F3(conj F4(proj2 GoalBand)))).
destruct Geo as(G1&G2&G3&G4&G5).
assert(Bmsg:w2n msg<dimword 64)by apply w2n_lt.
assert(BoOff:forall off,off<=72 ->w2n(bo+n2w off)%w=w2n bo+off)by(intros off O;apply Yo;lia).
assert(PlOff:forall off,off<=56 ->w2n(pl+n2w off)%w=w2n pl+off)by(intros off O;apply Yo;lia).
assert(Head:forall l,l=raw \/l=stable ->header_word l a ->w2n log+YP<=w2n a/\w2n a+8<=w2n tx).
{ intros l Which(off&O& ->).
assert(L:w2n bo+88<=w2n l/\w2n l+24<=w2n msg).
{ destruct Which as[-> | ->];[assert(In:Yh6 raw rdata rcap stable sdata scap raw 24)by(left;auto)|assert(In:Yh6 raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto)];destruct(Vs _ _ In);auto. }
assert(E:w2n(l+n2w off)%w=w2n l+off)by(apply Yo;lia).
rewrite E;destruct Which as[->| ->];lia. }
destruct Wa as[E|[E|[E|[E|[E|[E|(v&E)]]]]]].
- destruct E as[<-|[<-|[<-|[<-|[]]]]];[rewrite PlOff by lia|rewrite PlOff by lia|rewrite BoOff by lia|rewrite BoOff by lia];lia.
- subst a;rewrite BoOff by lia;lia.
- subst a;rewrite BoOff by lia;lia.
- subst a;rewrite BoOff by lia;lia.
- destruct(Head raw(or_introl eq_refl)E);lia.
- destruct(Head stable(or_intror eq_refl)E);lia.
- pose proof(Htx a v E);destruct(HeldAt a v E)as(b&len&_& (C1&_) &L1&_);lia.
Qed.
  End Q74.
Module Qcsr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaw QaJ Qai Qab Qan QQ QG QN QT Qaf Qag Qay Qln QuD Qxa Qez Qat QZ.
Import Qiz.
Import Qa8 Qau QaT Q2B QBs Q3i Qhj Qlu.
Import lemmas.
Import SourceSemantics Parameters.
Import Qaf Qah QeL QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qae.
Import Qcb QZ Qan QgF Qag QbY Qak Qc7 Qgn QaM Qab QXc.
Import QaP Qkp.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qat Qau QBs QDo Q3h QpL.
Import Qas QHR QbM Qbs Q2h QTy QnN Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa7 Q3Q Qjx QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm QVJ Qdu QIg Q5u Qp9 Qbg Q5R Q4Z Q3J QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA QZp QCd QcsU QIE QJb Qa5 QjO Qc4.
Import alist.
Import QpK QR3.
Import words alignment.
Import QIE QdB Qan Qah Qai QQ QG QN QJ Qaf QY Qae QaT Qau Qat Qay Qas QZ Qab QU QcX QaP Qaw QT QaJ QUb.
Import QRK QaM Qoy ProtectedGlobal Qak QEm.
Import Qhj Qkp QHm Qiz Qp9 Q0I Q55 Qpj Qlu Qc4 QbY Q8N QgF Qag Qez Qa7 QjO QcG3 Q7u.
Import extra.
Import SiteTracker QbL Qcb.
Import QIm Q8N Qag Qez Qa7 QRK QqP QU Qaw Qah QaJ QZ Qab Qiz QaM Qa5 Qas QG QN QT QJ Qaf QQ QY Qae.
Import QHm Qak Qoy Qai QcFD QcFC Qpj QbY Qc4 QcEh QgF QaW Qbg QcG3 Qhj Qlu Q0I QUb.
Import QcsW QcGc QcsX QcsY QcsV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem regions_at_environment input ctxt s0 k first en m e lower bs pl rows n bo arr c rcs(V:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->evaluate(Qc4.fresh_tx_call,en)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->Yob start first bo arr ->Yl first bo 32=Word rcs ->w2n c+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+52<=w2n bo ->Ylu bo arr pl rows n bs(fun x=>x=c)en ->Yl en bo 24=Yl first bo 24 ->YpK en bs bo arr -> (exists u,Yn en u/\forall b len,V b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n u) ->YuN en bs(fun items=>forall r,List.In r items ->Yav V r) ->exists tx log buf,Yn en tx/\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ YcK bs pl rows n bo arr tx log buf V e/\ forall b len a,V b len ->YC b len a ->memory e a=memory en a.
Proof.
intros D start U P At Fresh Path Time Mf Output Rcs Low Sponge Bo Arr Code CodeBo Inv Word Rows(u&Hu&Room0)VRows.
assert(Room:forall b len,V b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n u)by(intros b len O;destruct(Room0 b len O)as(R1&R2&R3);change(2701132496<=w2n bs)in Sponge;split;[lia|split;assumption]).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
set(cells:=fun x:word 64=>x=c)in*.
assert(RcsArr:w2n rcs<=w2n arr).
{ destruct Output as(pub&count&txs&rcs' &_&_&Fields&_&_&Hi).
destruct(proj2(proj2(proj2 Fields))32 rcs' (or_intror(or_introl eq_refl)))as(_&_&W2).
rewrite Rcs in W2;injection W2 as<-;lia. }
destruct(YUr start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm ltac:(exists c;reflexivity)ltac:(intros x ->;exact Low)Inv)as(Im&Tabs).
assert(Seen:reached Yaf en(Ydn false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(proj2 Inv c eq_refl)as CatEn.
destruct(YeiS start en m lower bs pl rows n bo arr c M B U P Te Site Fresh CatEn Rows)as(Old&Gap).
destruct(Y1B start en m false lower bo arr pl rows n bs c M B U P At Fresh Tm CatEn Low)as(ts&log&buf&dir&floor&J&_&_&Fl&Buf&Al&Size&G&Cat&_).
destruct(YjLT start en m lower bs pl rows n bo arr c ts log buf V M B U P Te Site Fresh CatEn VRows ltac:(intros hp b len Hp O;unfold Yn in Hu,Hp;rewrite Hu in Hp;injection Hp as<-;exact(Room b len O))G)as(HenTs&Lv).
assert(u=ts)by(unfold Yn in Hu,HenTs;rewrite Hu in HenTs;now injection HenTs);subst u.
assert(Early:forall b len,V b len ->w2n b+len<=w2n ts)by(intros b len O;exact(proj2(proj2(Room b len O)))).
pose proof(YjLR m bs pl rows n bo arr ts log buf _ V(Yeko m bs pl rows n bo arr ts log buf G)Lv)as Lm0.
pose proof(Yhm3 m bs pl rows n bo arr ts log buf _ Lm0 Arr(Gap ts log buf G))as Lm.
destruct(Yw0(Yfv "price")Ye0 _ _ _ _ _ Path(ltac:(vm_compute;reflexivity):first_before(Yfv "price")Ye0(Ydn false)=Some Yf4))as(p&Head&Tail).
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
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Ob).
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log))by(rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ CodeAt(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact J).
pose proof(reached_trans _ _ _ _ _ _ Mid R)as Rp.
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&SiteOut).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
set(reg:=Ynx(Yhm2(fun b len=>YpM bs pl rows n bo arr ts log buf b len \/V b len)bo arr)key)in*.
pose proof(proj1(proj1(proj2 Inv c eq_refl)))as BsEn.
pose proof(proj2 Lm)as(Bounds&_).
assert(InV:forall b len,V b len ->reg b len)by(intros b len O;left;left;right;exact O).
assert(InO:reg bo(Ydl bo arr))by(left;right;split;reflexivity).
destruct(YhnM input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf c dir floor key storage reg D U P Ro SiteOut Tail Time BoP Jp Sponge Bo Arr Code Fl ltac:(lia)Low Size Fit Sender ltac:(intros b len[[[(_&O)|O]|(-> &_)]|(-> &_)];[exact O|pose proof(proj1(Room0 b len O));lia|lia|lia])ltac:(intro Lo;left;left;left;split;[left;right;right;right;left;left;repeat(first[left;split;reflexivity|right])|exact Lo])Q L Qsmall Lsmall C Order(conj Sl Rt))as(Le&WordsE).
exists ts,log,buf.
pose proof Le as(Ge&BoundE&_).
pose proof Ge as(he&_&_&He&_&LimE&_&_&_&TsE&_).
split;[exact HenTs|split;[exact TsE|]].
assert(Lve:YcK bs pl rows n bo arr ts log buf V e)by exact(YjLS e bs pl rows n bo arr ts log buf reg V InV Le).
split;[exact Lve|].
pose proof G as(hm&_&_&Hm&_&LimM&_&TsHm&_).
pose proof(proj1(proj2 Lalloc)key Heap)as BoundA.
pose proof(w2n_lt ts)as Small.
assert(SpLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
assert(BoM:FLOOKUP(globals m)(strlit "bo")=Some(ValWord bo))by(destruct Im as((? & ? & ? & ? &_&_&_&_& (O&_) &_) &_);exact O).
pose proof(YjLQ start first m alloc lower bo arr rcs hm M B U P Mid Hd ltac:(lia)Mf Output BoM(eq_trans Old Word)Rcs Hm ltac:(lia))as WordsA.
assert(Keep:forall b len a,reg b len ->YC b len a ->w2n bo<=w2n a ->w2n(YD bs)+52<=w2n a -> (w2n a<w2n bo+88 \/w2n rcs<=w2n a) ->w2n a+8<=w2n ts ->w2n a+8<=w2n key ->memory e a=memory m a).
{ intros b len a O A L1 L2 L3 L4 L5.
rewrite(WordsE b len a O A ltac:(lia) (or_introl L1)L2),(Recover a ltac:(lia)L5);exact(WordsA a L3 ltac:(lia)). }
intros b len a O A.
destruct(Room0 b len O)as(R1&_&_);pose proof(Early b len O)as R3;pose proof(BoundA b len ltac:(left;right;exact O))as(_&_&R4);destruct A as(A1&A2).
rewrite(Keep b len a(InV b len O)(conj A1 A2)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)).
destruct(Ytx start en m lower M B Site U P Te Fresh)as(top&Htop&_&_&_&_&FreshWords).
assert(top=ts)by(unfold Yn in Htop,HenTs;rewrite HenTs in Htop;now injection Htop);subst top.
apply FreshWords;unfold sourceBase in SpLow;lia.
Qed.
  Theorem regions_to_message input ctxt s0 k lower b en site bo arr pl rows n bs c rcs(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n c+8<=w2n bs ->w2n(YD bs)+64<=w2n arr+128 ->w2n(YD bs)+52<=w2n bo ->mapped b ->Yob start b bo arr ->Yl b bo 32=Word rcs ->reached QG.entry_call start Yaf en ->Ygx b bo arr pl rows n bs c en ->reached Yaf en YcQ site -> (exists e,Y03 start site e(lower+1)) -> (exists u,Yn en u/\forall b len,X b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n u) ->YuN en bs(fun items=>forall r,List.In r items ->Yav X r) ->exists tx,Yn en tx/\FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\ YuN site bs(fun items=>forall r,List.In r items ->Yav X r) /\ forall b len a,X b len ->YC b len a ->memory site a=memory en a.
Proof.
intros D start U P Sponge Bo Arr Low Code CodeBo Mb Seed Rcs At(_&Inv&Word24&RowsEn)Hit(e&Route)Room Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Route as(pre&mid&PreAt&Fresh&ToE&ToSite&Te&Heap&Frame&Keep).
assert(PreSite:reached Yaf pre YcQ site).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjLa start en pre site M At PreAt Hit PreSite)as<-.
destruct(regions_at_environment input ctxt s0 k b en mid e lower bs pl rows n bo arr c rcs X D U P At Fresh ToE ltac:(lia)Mb Seed Rcs Low Sponge Bo Arr Code CodeBo Inv Word24 RowsEn Room Rows)as(tx&log&buf&Hen&TsE&Layout&Words).
destruct Frame as((eh&top&Eh&Top&Span) &_&Dom&Byte&Keys).
destruct Room as(u&Hu&Room).
assert(u=tx)by(unfold Yn in Hu,Hen;rewrite Hu in Hen;now injection Hen);subst u.
pose proof Layout as(_&Bound&_).
exists tx;split;[exact Hen|split;[rewrite(Keys(strlit "ts")(or_introl eq_refl));exact TsE|split]].
- exact(YjLM e site bs pl rows n bo arr tx log buf X eh Layout Eh Dom Byte(fun a A B=>Keep eh a Eh(N.le_trans _ _ _ Sponge A)B)).
- intros b0 len a O A.
destruct(Room b0 len O)as(R1&_&_);destruct(Bound eh Eh b0 len O)as(_&_&R3);pose proof A as(A1&A2).
rewrite(Keep eh a Eh ltac:(lia)ltac:(lia));exact(Words b0 len a O A).
Qed.
End Qcsr.
Module Qcss.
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
Import QZ Qag Qah QQ Qai QJ QY QN QG Qak Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QzM QSq QdB Qq7 QJ Qae Qai Qab Qan QQ QG QN QT Qac Qag Qay Qln QuD QfQ Qxa QeD Qat QZ.
Import Qiz QkD.
Import Qa8 Qau QaT QeN Qb2 Q2B QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QnM QJ SiteTracker QU QG QQ QN QT QY Qai Qae.
Import Qcb QZ Qan Qag QbY Qak Qac Qc7 Qgn QaM Qab QXc.
Import QaP.
Import QY1 QkD ProtectedGlobal Qbv Qbj.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qat Qau QeJ QBs QDo Q3h QpL.
Import Qas QHR QaE QbM Qbs Q2h QTy QnN Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Qgu Qd3 QfJ Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm QVJ Qdu QIg Q5u Qp9 Qd8 Q5R Q4Z Q3J QyC QQA QTc QhP QcO Qmq Qpf QMX QU4 QlD QJ5 Q3D QYS QSr QZ7 QcsT QEA QZp QCd QcsU Qa5 QL9 QSq.
Import alist.
Import words alignment.
Import QdB Qan Qah Qai QQ QG QN QJ QY Qae QaT Qau Qat Qay Qas QZ Qab QU Qac QaP Qbj QT.
Import QaM Qb2 ProtectedGlobal Qak QEm.
Import QnM QHm Qiz Qp9 QbY Qag.
Import extra.
Import SiteTracker QbL Qcb.
Import Qag Qd3 Qgu QqP QU Qah QZ Qab Qiz QaM Qa5 Qbv Qas QG QN QT QJ QQ Qac QY Qae.
Import QHm Qak Qai QcEq QbY.
Import QcsV QuD QCd QcsX QzM QEA QV6 Qcsq QSr Qwr QYS.
Import FunctionalExtensionality PropExtensionality.
Import QEG Quz Q74 QZ7 Qcsp Qcsr Q9S QcsU QcsT QEA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YjM4:forallb(Qag.entry_ok(Yag false)YhP)(functions guestAst)=true/\True.
Proof. split;[vm_compute;reflexivity|exact I]. Qed.
Lemma YjM5:keeps_key(strlit "bal_accounts")YhP Yaf=true/\keeps_key(strlit "bal_accounts")YhP Ybe=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YjM6:keeps_key(Yag false)YhP Yaf=true/\keeps_key(Yag false)YhP Ybe=true.
Proof. vm_compute;split;reflexivity. Qed.
  Lemma YjM7 start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held(X:word 64->N->Prop):YJo start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->YuN site bs(fun items=>forall r,List.In r items ->Yav X r) -> (forall b len,X b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n tx) ->YJo start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first(fun b len=>owns b len \/X b len) (fun p v=>held p v \/(exists b len,X b len/\YC b len p) /\v=memory site p).
Proof.
intros(Layout& (Sender&SenderCell&SenderAl&SenderOwn) & (Cover&Rec&Vs&RawTop&StTop&HeldTop) & (Tables&Cold&Stor&ScanSeed&Warm&Rest) &Links& (Sl1&Sl2&Sl3&Sl4&Sl5&Sl6&Sl7&HeldV) &Order)Rows Size.
pose proof Order as(MsgP&Geo&KeyBo&KeyTx&O1&O2&O3&O4&O5&HeldAt).
pose proof Geo as(G1&G2&G3&G4&G5).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BT&TF&FM&_&_&Bs&Ts&_).
split;[exact Layout|split;[|split;[|split;[|split;[exact Links|split]]]]].
- exact(conj Sender(conj SenderCell(conj SenderAl(or_introl SenderOwn)))).
- split;[intros b len In;left;exact(Cover b len In)|split;[left;exact Rec|split;[|split;[exact RawTop|split;[exact StTop|]]]]].
+intros b len In;destruct(Vs b len In);split;[now left|assumption].
+intros p v[Hv|((b&len&In& (_&A2)) &_)];[exact(HeldTop p v Hv)|destruct(Size b len In);lia].
- split;[|exact(conj Cold(conj Stor(conj ScanSeed(conj Warm Rest))))].
refine(YjLI(set_locals ls(dec_clock site))bs tx msg fence first owns X Tables Warm _ Rows _).
+exact(proj1(proj1 Links bs tx Bs Ts)).
+intros b len In;destruct(Size b len In)as(X1&X2&X3);split;[lia|split;assumption].
- split;[exact Sl1|split;[exact Sl2|split;[exact Sl3|split;[exact Sl4|split;[exact Sl5|split;[exact Sl6|split;[exact Sl7|]]]]]]].
intros p v[Hv|(_& ->)];[exact(HeldV p v Hv)|reflexivity].
- refine(conj MsgP(conj Geo(conj KeyBo(conj KeyTx(conj O1(conj O2(conj O3(conj O4(conj O5 _))))))))).
intros p v[Hv|((b&len&In&A) &_)].
+destruct(HeldAt p v Hv)as(b&len&O&R);exists b,len;split;[now left|exact R].
+destruct(Size b len In);exists b,len;split;[now right|split;[exact A|lia]].
Qed.
  Theorem YjM8 input ctxt s0 k lower out0 en caller cut b env fee site ls ret packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held hp hdir parts records zones index:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->reached QG.entry_call start Yas out0 ->reached Yas out0 Yaf en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->reached Yaf en Yd4 caller ->evaluate(Yb4,caller)=(None,cut) ->lower<=clock cut ->Yob start b bo arr ->Yl b bo 32=Word rcs -> (forall pub count,reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->reached Yaf en YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->caller=set_var(strlit "out")(ValWord packet)(set_locals(locals site)ret) ->YdS start caller bs arr ->YIl start site(lower+1)bs ->YHo site ->FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->YJo start site ls packet key bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->YjL8 start lower bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->let V:=Yh6 raw rdata rcap stable sdata scap in let X:=YjLp en hdir parts records zones index in Yn en hp ->w2n hp<=w2n packet ->YcW en hp hdir parts records zones -> (forall b len,V b len ->YcL parts records zones b len) ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yq index)) ->YaD en hp index ->Yav V index -> (forall b len,X b len ->owns b len) -> (forall b len a,X b len ->YC b len a ->held a(memory site a)) -> (forall b len a,X b len ->YC b len a ->memory site a=memory en a) ->YjLr ret bs arr tx msg V ->Yiw8 start caller bo arr pl rows n bs/\QDo.Yiw5 start caller bo arr pl rows n bs/\ memory caller(bo+n2w 32)%w=Word rcs/\ (forall a,YgA pl bo a ->memory caller a=memory site a).
Proof.
intros D start U P Seeds Digit Nib Sponge PlBs Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Site Enter Body Tr Eq Cache(env0&pl0&rs0&n0&bo0&arr0&tx0&log0&buf0&Via&TsS&JS&Packet)FeeLinks Env Fee Fd(Layout& (Sender&SenderCell&SenderAl&SenderOwn) & (Cover&Rec&Vs&RawTop&StTop&HeldTop) & (Tables&Cold&Stor&ScanSeed&Warm&SenderReg&Empty&Dest&Safe) & (Links&Inv&Names&BufG) &Slots&Order) (Joint&Create&Sources)V X Hen HpP Den Prot NmE ReadyE IxV XOwn XHeld XSite CacheR.
set(watch:=Y5Y pl bo raw stable held)in*.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out Under)Site)as RootS.
pose proof Order as(MsgP&Geo&KeyBo&KeyTx&_&_&_&_&_&HeldAt).
pose proof Tables as(ht&os&fs&ws&Hht&_&_&BT&TF&FM&_).
assert(tx0=tx)by(pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Q&_);change(FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx))in Q;rewrite TsS in Q;now injection Q).
assert(log0=log)by(pose proof(proj1 Names)as Q;change(FLOOKUP(globals site)(strlit "journal")=Some(ValWord log))in Q;rewrite JS in Q;now injection Q).
subst tx0 log0.
assert(Owner:YzY site tx log).
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&BsS&_).
destruct Geo as(G1&G2&G3&G4&G5);exact(proj2(FeeLinks bs tx log BsS TsS JS ltac:(lia)ltac:(lia))). }
assert(Fits:forall a,watch a ->w2n pl<=w2n a/\(exists b len,owns b len/\YC b len a) /\ ~(w2n log<=w2n a<w2n log+YP) /\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\w2n a+8<=w2n msg).
{ refine(YjL7 bo arr pl rows n bs raw stable tx log buf floor msg fence first owns held Geo KeyTx KeyBo PlBs _ Cover Rec _ _).
- lia.
- intros l[-> | ->];[assert(In:Yh6 raw rdata rcap stable sdata scap raw 24)by(left;auto)|assert(In:Yh6 raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto)];destruct(Vs _ _ In);auto.
- intros p v H;split;[exact(HeldAt p v H)|exact(HeldTop p v H)]. }
destruct(wide_children_from_calls input ctxt s0 k lower bo arr pl rows n bs c site ls ret(ValWord packet)key msg ptr tx log buf dir floor fence first owns watch D U P Seeds Digit Nib Sponge ltac:(lia)ltac:(destruct Geo as(_&_&G3&_);lia)Links env0 Via Owner(ex_intro _ pl0(ex_intro _ rs0(ex_intro _ n0(ex_intro _ bo0(ex_intro _ arr0(ex_intro _ buf0 Packet))))))Sender SenderCell SenderAl SenderOwn Cover Fits RootS Enter Body Tr Layout(conj Names Geo)Tables Cold Stor ScanSeed Warm SenderReg Empty Dest Safe Joint Create Sources)as(Pr&Pl&Cl).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Out Under)).
assert(Msite:mapped(set_locals ls(dec_clock site)))by exact(path_mapped _ _ _ _ M0 RootS).
assert(Mem:forall a,watch a ->memory ret a=memory site a).
{ pose proof Layout as(LMsg&LIn&LPtr&LKind&_&_&_&_&LBefore).
destruct(Yza _ ret _(proj1 Msite)Body)as(o&E&PkS&_);injection E as<-.
destruct(Yihh start lower bo arr pl rows n bs c site ls ret msg ptr packet tx log buf dir floor fence first owns watch M0 RootS Enter Body Tr LMsg LIn LPtr LKind PkS Cover Tables LBefore(fun a W=>ltac:(pose proof(proj2(proj2(proj2(proj2(Fits a W)))));lia))Pr Pl Cl(Ycc site(set_locals ls(dec_clock site))eq_refl Links))as(_&_&_&_&Keep).
intros a W;exact(Keep a W ltac:(pose proof(proj2(proj2(proj2(proj2(Fits a W)))));lia)). }
assert(RcsAt:memory caller(bo+n2w 32)%w=Word rcs).
{ pose proof Slots as(_&_&Cell0&_);rewrite Eq;change(memory ret(bo+n2w 32)%w=Word rcs).
rewrite(Mem(bo+n2w 32)%w ltac:(unfold watch,Y5Y;right;left;reflexivity));exact Cell0. }
cut(Yiw8 start caller bo arr pl rows n bs/\QDo.Yiw5 start caller bo arr pl rows n bs); [intros(Q1&Q2);refine(conj Q1(conj Q2(conj RcsAt _)));intros a W;rewrite Eq;exact(Mem a(or_introl W))|].
refine(loop_geometry_from_message input ctxt s0 k lower out0 en caller cut b env key fee site ls ret packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held D U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Site Enter Body Tr Eq Cache _ _(or_intror(conj SenderAl SenderOwn))Env Fee Fd).
- split;[exact Layout|split;[exact Cover|split;[exact Rec|split;[exact Tables|split;[|split;[exact(conj Pr(conj Pl Cl))|split;[exact(conj Links(conj Inv(conj Names BufG)))|split;[exact Slots|split;[exact Order|]]]]]]]]].
+intros a W;pose proof(proj2(proj2(proj2(proj2(Fits a W)))));lia.
+intros stop0 OwnR RegR CatR.
pose proof OwnR as(top&_&_&_&Top&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(proj2(proj2(Fit packet _(or_intror(conj eq_refl eq_refl)))))as TopP.
refine(YjLs en ret hp top bs pl rows n bo arr c tx msg fence first _ hdir parts records zones index V Men _ _ Hen Top ltac:(lia)_ _ Den Prot NmE ReadyE IxV _(fun b0 len In=>proj2(Vs b0 len In)) (fun b0 len In=>or_introl(proj1(Vs b0 len In))) (or_introl Rec) (fun b0 len In=>or_introl(XOwn b0 len In))OwnR CatR CacheR).
*rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs site=memaddrs en);rewrite(proj2(path_mapped _ _ _ _ M0 RootS)),(proj2 Men);reflexivity.
*rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body))));exact(reached_byte_order _ _ _ _ Site).
*rewrite(Yap _ _(proj1 accounts_key_preserved)(Ybe,set_locals ls(dec_clock site))(proj1 Msite)(proj2 YjM5)_ _ Body).
exact(proj2(Yai _ _(proj1 accounts_key_preserved)_ _ _ _(proj1 Men)(proj1 YjM5)Site)).
*rewrite(Yap _ _(proj1 YjM4)(Ybe,set_locals ls(dec_clock site))(proj1 Msite)(proj2 YjM6)_ _ Body).
exact(proj2(Yai _ _(proj1 YjM4)_ _ _ _(proj1 Men)(proj1 YjM6)Site)).
*intros b0 len a In A;rewrite(Mem a);[exact(XSite b0 len a In A)|].
unfold watch,Y5Y;do 6 right;exists(memory site a);exact(XHeld b0 len a In A).
- rewrite Eq;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;cbn;exact Sender.
Qed.
End Qcss.
Module Qcst.
  Import Base.
Import words.
Import Qau.
  Class CachePin:Type:=cache_pin:word 64->table_instance->Prop.
End Qcst.
Module Qcsu.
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
Import Parameters.
Import words.
Import SourceSemantics.
Import alignment.
Import QcD Qhc Qbnm Qbl Qag Q8c Qan QI4 QcP QaE QQ Qd2 Qbh Qai Qaf Qc4 QJ QbX QN Qat Qau QG Qay Qee QjO Qae Qa0 QcA Qad Qct QIE Qas Qcq QvE Qcst.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Definition fresh_calls:=Eval vm_compute in fwd_iter 12(Qd2.callees Qc4.fresh_tx_call).
Local Definition fresh_member f:=List.existsb(fun g=>bool_decide(f=g))fresh_calls.
Local Opaque evaluate guestAst Yi.
Definition prior_cache(start pre:state 64 HostMemory.HostMemory) (bs bo arr log:word 64) :=exists hp world item old,Yn pre hp/\(cache_pin world item/\Ya6 start world) /\ Yb0 pre hp world item/\Ych pre world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\ List.Forall2(YaV pre bs)(block_rows++[YaJ])old/\ Yd6 pre hp(Yoo world item)old.
Lemma prior_cache_allocate(start pre m:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Qc4.fresh_tx_call pre ->lower<=clock pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->prior_cache start pre bs bo arr log ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->exists world item,(cache_pin world item/\Ya6 start world) /\ Yb0 m tx world item/\Ych m world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\ YcK bs pl rows n bo arr tx log buf(Yoo world item)m.
Proof.
intros M Base U P At Time Fresh Seed Active.
destruct Seed as(hp&world&item&old&H& (Pin&Work) &Cache&Place&Gap&Bl&Group).
destruct(Ytx start pre m lower M Base At U P Time Fresh)as(tx0&Ptr&T& (_&Dom&Byte&Words)).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Active as(_&_&_&_&_&_&Bt&_&_&T0&_).
rewrite T in T0;injection T0 as<-.
destruct(YPI start pre m M Base At Fresh)as(addr&stop&Lo&Next&T1&Q&Al&Span&Tables).
rewrite T in T1;injection T1 as<-.
pose proof Work as(Low&_).
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
pose proof(YlI pre hp world item Min Cache)as Fit.
pose proof(Yap _ _(proj1 Yiay)(Qc4.fresh_tx_call,pre) (YJ _ _(proj1 M)_ _ At)(proj2 Yiay)_ m Fresh)as Gl.
exists world,item;split;[exact(conj Pin Work)|split;[|split;[|split;[exact Gap|]]]].
- refine(YiZ pre m hp hp world item Cache(N.le_refl _)Gl Dom Byte _).
intros b len x S W;destruct(Fit _ _ S)as(L&_&Top);unfold YC in W;apply Words;lia.
- apply(placed_cache_frame pre m hp world bs item Cache Place);intros;apply Words;unfold sourceBase in Min;lia.
- split;[exact Active|split].
+intros h Hh b len R;destruct(Fit _ _ R)as(L&Size&Top).
unfold Yn in Hh;rewrite Q in Hh;injection Hh as<-;lia.
+intros h os fs Hh O F0 Gr.
assert(B0:88<=w2n bs).
{ destruct Active as(top&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))).
}
pose proof(Ycxy pre m bs hp old B0 Bt Dom Words Bl)as Bm.
pose proof(Fit world 40(or_introl(conj eq_refl eq_refl)))as(_&_&Wtop).
destruct(Yclk m hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
pose proof(Ycxs pre m hp stop _ old fresh Group(fun b len R=>proj2(proj2(Fit b len R)))ltac:(lia)ltac:(lia)Dom Byte Words Layout)as All.
assert(Eo:os=old).
{ refine(Yvu m h stop bs _ os old O Bm _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_introl I)))).
}
assert(Ef:fs=fresh).
{ refine(Yvu m h stop hp _ fs fresh F0 Slots _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_intror I)))).
}
subst os fs;intros r I b len x k0 R;exact(proj2(proj1 All r I)b len x k0(or_introl R)).
Qed.
End Pin.
End Qcsu.
Module Qcsv.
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
Import HostMemory.
Import QcD Qhc Qas QIm Q8c Qan Qbo QaE QaM Qd2 QIE QJ Qa5 QN Qat Qau Qay Qct QTS Qcst.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Definition warm_cut:=before_mark YnP Yen.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qd2.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Local Opaque evaluate guestAst Yi.
Definition admission_cache {F}(e:state 64 F)bs pl rows n bo arr tx log buf:=exists world item,(cache_pin world item/\w2n YG<=w2n world) /\Yb0 e tx world item/\ Ych e world bs/\ (forall c k,YV item c k -> (w2n c+k<=w2n bs \/w2n(YD bs)+64<=w2n c) /\YU log YP c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) /\ YcK bs pl rows n bo arr tx log buf(Yoo world item)e.
End Pin.
End Qcsv.
Module Qcsw.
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
Import HostMemory.
Import SourceSemantics.
Import QcD Qhc QZ Qan QaE QIE QbG QTS Qat Qau Qay Qae Qct QcXj Qcst Qcsv.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Lemma reserve_high_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item regions:cache_pin world item ->w2n YG<=w2n world ->Yb0 s tx world item ->Ych s world bs -> (forall c k,YV item c k -> (w2n c+k<=w2n bs \/w2n(YD bs)+64<=w2n c) /\YU log YP c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->YcK bs pl rows n bo arr tx log buf regions s -> (forall c k,YV item c k ->w2n(YD bs)+64<=w2n c ->regions c k) ->admission_cache s bs pl rows n bo arr tx log buf.
Proof.
intros Pin Low Cache Placed Gap(Active&_&Apart)High.
exists world,item;refine(conj(conj Pin Low)(conj Cache(conj Placed(conj Gap(conj Active _))))).
pose proof(YlI s tx world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
split.
- intros h H b len Region;destruct(Fit _ _ Region)as(L&Size&End).
destruct Active as(top&_&_&Ptr&_&_&_&Bound&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-;lia.
- intros h old fresh H Bl Tx Group r I b len c k Region Sg.
destruct(Fit _ _ Region)as(L&_).
assert(Below:w2n b+len<=w2n bs \/regions b len).
{ destruct Region as[(-> & ->)|Seg].
- destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Placed as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->;left;lia.
- destruct(proj1(Gap _ _ Seg))as[Early|Late];[now left|right;exact(High _ _ Seg Late)].
}
destruct Below as[Early|Late];[|exact(Apart h old fresh H Bl Tx Group r I b len c k Late Sg)].
destruct(proj1 Group r I)as(_&Away).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c k).
{ apply Away;[left;unfold YbC;right;right;right;right;right;auto|exact Sg].
}
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
Qed.
End Pin.
End Qcsw.
Module Qcsx.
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
Import HostMemory.
Import SourceSemantics.
Import QcD Qhc QZ Qan QaE QIE QTS Qat Qau Qay Qct QcXj QoA QoN QcXk Qcst Qcsv Qcsw.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Lemma admission_region_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf world item base:cache_pin world item ->w2n YG<=w2n world ->w2n bs<=w2n log ->Yb0 s tx world item ->Ych s world bs -> (forall c k,YV item c k -> (w2n c+k<=w2n bs \/w2n(YD bs)+64<=w2n c) /\YU log YP c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->YcK bs pl rows n bo arr tx log buf(Yiav bs world item base)t -> (forall b len a,Yiav bs world item base b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a) ->admission_cache t bs pl rows n bo arr tx log buf.
Proof.
intros Pin Low Log Cache Placed Gap Name Dom Byte Layout Keep.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a L U;apply(Keep world(w2n bs-w2n world)a);[right;left;auto|unfold YC;lia|lia].
}
refine(reserve_high_cache t bs pl rows n bo arr tx log buf world item _ Pin Low _ _ Gap Layout _).
- refine(YiZ s t tx tx world item Cache(N.le_refl _)Name Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
+apply Older;unfold YC in Cell;lia.
+destruct(Gap b len Seg)as([Early|Late] &Sep&_).
*pose proof(Yt3 _ _ _ Ready _ _ Seg).
apply Older;unfold YC in Cell;lia.
*apply(Keep b len a);[right;right;auto|exact Cell|unfold YU in Sep;unfold YC in Cell;lia].
- exists lo,hi;split;[exact Min|].
apply(YrK s t world bs lo hi(Yq item)Forest Eq Room).
intros a L U;apply Older;lia.
- intros;right;right;auto.
Qed.
End Pin.
End Qcsx.
Module Qcsy.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QcD Qbnm Qcb Qe3 QT Qag QU Q8c Qan Qd1 QQ QcY Qd2 QIE Q9J Q8l QVb QJC Qai QoN Qaf QJ QbX Qaj QTS QcXk QY QN QG Qay QcXl Qcst Qcsv Qcsx.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Definition located_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf:= (forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya6 start world) /\ admission_cache s bs pl rows n bo arr tx log buf.
Lemma located_cache_data {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf c dir floor:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros M Data Dom Byte Scan(Work&world&item& (Pin&Low) &Cache&Place&Gap&Lc).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
split;[now rewrite Gl|].
exists world,item;refine(conj(conj Pin Low)(conj _(conj _(conj Gap _)))).
- refine(YiZ s t tx tx world item Cache(N.le_refl _)_ Dom Byte _).
+now rewrite Gl.
+intros;now rewrite Mem.
- apply(placed_cache_frame s t tx world bs item Cache Place);intros;now rewrite Mem.
- exact(proj1(ordinary_lookup_data s t bs pl rows n bo arr tx log buf _ c dir floor M Data Dom Byte Lc Scan)).
Qed.
Local Definition read_cut:=Yh guestFn_get_account.
Local Definition read_calls:=Eval vm_compute in fwd_iter 22(Qd2.callees read_cut).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Opaque evaluate guestAst Yi.
Theorem account_located_cache input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key nib value(base:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out read_cut s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n log ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx -> (forall b len,base b len ->w2n bs<=w2n b) ->query_owned base key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf base s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(read_cut,s)=(Some(panSem.Return value),t) ->lower<=clock t ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Out Here Nib NB SB Floor Log Cell Buf Code High Q Name Layout Scan Run Time(Work&world&item& (Pin&Low) &Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_&_&w&K&Bound).
pose proof Nib as AtNib.
rewrite(Ykt input ctxt s0 k out s _ D Out Here)in Nib.
change(FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as<-.
set(regions:=Yiav bs world item base).
assert(Cover:forall b len,regions b len ->w2n w+64<=w2n b/\w2n YG<=w2n b).
{ pose proof Cache as(_&_&_&Room&Ready).
intros b len[B|[(-> &_)|(Seg&_)]];[specialize(High b len B);lia|lia|].
pose proof(Yt3 _ _ _ Ready _ _ Seg);lia.
}
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)].
}
pose proof(reached_trans _ _ _ _ _ _ Out Here)as At.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as Cs.
pose proof(Yap _ _(proj1 Yiax)(read_cut,s)Cs(proj2 Yiax)_ t Run)as Gl.
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor regions w key value D At AtNib NB SB ltac:(lia)ltac:(lia)Cover Cell Buf Code U P(Yiaw s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)Scan Query Name Run Time)as(Lt&_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
exact(admission_region_cache s t bs pl rows n bo arr tx log buf world item base Pin Low Log Cache Place Gap Gl Dom Byte Lt(fun b len a R W _=>Keep b len a R W)).
Qed.
End Pin.
End Qcsy.
Module Qcsz.
  Import Qhc Qan Qgu.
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
Import Parameters.
Import QcHs Qkp Qaw QIm QlD QcFC Qah QaJ QaM QQ Q7u QcFD Q0I Qai Qoy QJ QY QN QG Qae Qak Qba Qco QcXe QcXl QcD QoA Qct QoN QbX QaE Qcq Qas Qay QZ QIE Qat Qau Qbj Q3A Qcst Qcsy.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start pre m e first lower bs pl rows n bo arr ws cells -> (forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->exists world item,(cache_pin world item/\Ya6 start world) /\ Yb0 m tx world item/\Ych m world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\ YcK bs pl rows n bo arr tx log buf(Yoo world item)m) ->caller_path(Yfv "price")Yf4 p(Ydn false)m ->caller_path Ye0 Yen e Yf4 p ->lower<=clock p ->Yaw p ->forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->located_cache start p bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Index Source Head Tail Time Live tx' log' buf' J' B' Group'.
destruct(Source tx' log' buf' J' B' Group')as(world&item& (Pin&Work) &Cache&Place&GapC&Layout).
destruct Index as(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap).
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1B start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUr start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
rewrite J' in Journal;injection Journal as<-;rewrite B' in Name;injection Name as<-.
pose proof Group' as(_&_&_&_&_&_&_&_&_&T' &_).
pose proof Group as(h&_&_&H&_&_&_&TxFit&_&T&_).
rewrite T' in T;injection T as<-.
destruct Catalog as((_&_&Pl&_) &_&_&hcat&tabcat&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At ltac:(lia)Head)as(alloc&key&ToAlloc&Hp&Sender&Transfer).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx' log' buf' c dir floor M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G&C&Words&Move).
pose proof Work as(Sponge&_& (digits&HpD&Dig) &_).
assert(Digits:Yif start world).
{ intros w Hw;unfold Yn in HpD,Hw;rewrite HpD in Hw;injection Hw as<-;exact Dig.
}
destruct(YiaW input ctxt s0 k pre m p lower world D U P Root Fresh Time Head Sponge Digits)as(Gl&Keep).
specialize(Keep alloc key ToAlloc Hp).
pose proof G as(h0&_&_&H0&_&_&_&TxKey&_).
unfold Yn in H0;rewrite Hp in H0;injection H0 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(YbJ _ _ _ _ A)as Dom.
pose proof(reached_byte_order _ _ _ _ A)as Byte.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx' -> (w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory p a=memory m a).
{ intros a L U0 Away;rewrite Keep by lia;exact(Words h a H Away ltac:(lia)).
}
pose proof Cache as(Bind& (_&Slot) &_&Room&Ready).
pose proof Place as(loCache&hiCache&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- intros w W;rewrite Gl,Bind in W;injection W as<-;exact Work.
- exists world,item;split;[exact(conj Pin Sponge)|split;[|split;[|split]]].
+refine(YiZ m p tx' tx' world item Cache(N.le_refl _)Gl Dom Byte _).
pose proof(YlI m tx' world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Sponge)Cache)as Fit.
intros b len x S W;pose proof(Fit b len S)as(_&_&Top).
destruct S as[(-> & ->)|Seg];unfold YC in W.
*apply Older;lia.
*pose proof(Yt3 _ _ _ Ready _ _ Seg).
pose proof(proj1(proj2(proj2(GapC b len Seg))));apply Older;lia.
+exists loCache,hiCache;split;[exact Min|].
apply(YrK m p world bs loCache hiCache(Yq item)Forest Eq Room).
intros x L U0;apply Older;lia.
+intros b len Seg;destruct(GapC b len Seg)as(L&J&_&Sides);exact(conj L(conj J Sides)).
+destruct(Transfer bs pl rows n bo arr tx' log' buf' c dir floor _ ltac:(lia)ltac:(lia) (Move _ Layout)C)as(_&_& (Active&Size&Apart) &_).
split;[exact Active|split].
*intros top Ptr0 b len R;exact(Size top Ptr0 b len(or_introl R)).
*intros top old fresh Htop Bl Tr Gr q I b len x k0 R;exact(Apart top old fresh Htop Bl Tr Gr q I b len x k0(or_introl R)).
Qed.
End Pin.
End Qcsz.
Module Qct0.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQD QfJ QcQE Qbw Qcb QjP Qe3 QT QU QcFH Qan Qbj Qah QSQ QaM QQ QIE Q8l Q55 QUb Qb2n QJC Qac Qai QJ QaV Qab QcXl Qfn QY QN Qb2q QG Qay Qak Qba Qx8 Qco.
Import panLang.
Import extra.
Import QchH Qcst Qcsy.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfv "sender").
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Theorem admission_sender_cached_tail input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yel9 s tx h ->query_owned regions key ->YcK bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->Yaw s ->exists next last,reached check s checked_account_tail next/\ evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya next(strlit "sender")key/\YEg next tx key/\ YcK bs pl rows n bo arr tx log buf regions next/\ withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yaw next/\ (w2n bs<=w2n log ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start next bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct ProofBatch0124.QcQE.YelE as(Prefix&Pure).
destruct(Yhc _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykp _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y9u _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yekm input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite ProofBatch0124.QcQE.Ye8N in Sub,Seen.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbj.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbj.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Yel9 en tx h).
{ apply(YelA s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty].
}
pose proof(Yhka input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yaw en).
{ apply(Ycc seen en eq_refl).
exact(YIp s seen Data(YbJ _ _ _ _ Seen) (Qbj.reached_byte_order _ _ _ _ Seen)Links).
}
destruct(YiIk input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|split;[exact(Ycc mid q eq_refl Keep)|]].
2:{ intros Log Cache.
pose proof(located_cache_data start s seen bs pl rows n bo arr tx log buf c dir floor Ms Data(YbJ _ _ _ _ Seen)(Qbj.reached_byte_order _ _ _ _ Seen)Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en mid lower bs pl rows n bo arr tx log buf c dir floor key nib value regions D U P Out(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo SB Floor Log Cell Buf KeyFit ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Get ltac:(cbn in Time;lia)Lc).
}
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End Pin.
End Qct0.
Module Qct1.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QhV QxR Qcb Qe3 QqP QT Qag Q8c QbCu QQ Qd2 QIE Qb2o Qb2z Q55 QUb Qun QoN Qaf QJ QcXk QcXl QY QN Qat Qgu QG Qay Qae QchI Qcst Qcsx Qcsy.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Definition suffix_cut:=Qb2o.checked_account_tail.
Local Definition suffix_calls:=Eval vm_compute in fwd_iter 22(Qd2.callees suffix_cut).
Local Definition suffix_member f:=List.existsb(fun g=>bool_decide(f=g))suffix_calls.
Local Opaque evaluate guestAst Yi.
Theorem suffix_located_cache input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let base:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out suffix_cut s ->w2n bs<=floor ->w2n bs<=w2n log ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YcK bs pl rows n bo arr tx log buf base s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(suffix_cut,s)=(Some(panSem.Return rv),t) ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros base D start Out Site Floor Log Cell Buf Early End Layout Scan Run(Work&world&item& (Pin&Low) &Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &_).
assert(Digits:Yif start world).
{ intros w Hw;unfold Yn in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig.
}
set(regions:=Yiav bs world item base).
set(saved:=Yiav bs world item(fun _ _=>False)).
set(watch:=fun u:state 64 HostMemory.HostMemory=>forall b len a,saved b len ->YC b len a ->memory u a=memory s a).
assert(Sub:forall b len,saved b len ->regions b len)by(intros b len[Bad|R];[contradiction|right;exact R]).
assert(Code:forall u v r,reached Yas out(Yh guestFn_get_code)u ->mapped u ->YcK bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) -> (forall b len a,regions b len ->YC b len a -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory v a=memory u a) ->watch v).
{ intros u v r Here _ L Prev _ Keep b len a R W.
rewrite(Keep b len a(Sub b len R)W);[exact(Prev b len a R W)|].
destruct(Yo1 input ctxt s0 k out _ u D Out Here)as(block&Name&Key).
destruct L as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Ywd input ctxt s0 k out _ u _ _ D Out Here Bs Key).
destruct R as[Bad|[(-> & ->)|(_&Later)]];[contradiction| |];unfold YC in W;lia.
}
assert(Price:forall u v r,reached suffix_cut s YsD u ->evaluate(YsD,u)=(Some(panSem.Return r),v) ->YcK bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Here Exec _ _ Prev b len a R W.
rewrite(YfJj input ctxt s0 k u v world r D Digits(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))Exec a);[exact(Prev b len a R W)|].
destruct Cache as(_&_&_&Room&Ready).
destruct R as[Bad|[(-> &_)|(Seg&_)]];[contradiction|unfold YC in W;lia|].
pose proof(Yt3 _ _ _ Ready _ _ Seg);unfold YC in W;lia.
}
destruct(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Floor Cell Buf Early End ltac:(intro H;left;left;split;[apply QhV.active_key_region|exact H])ltac:(intros u v E Prev b len a R W;rewrite E;exact(Prev b len a R W))Code Price Run(conj(Yiaw s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout) (conj Scan(fun _ _ _ _ _=>eq_refl))))as((Active&Ext&Apart) &_&Keep).
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))as Cs.
pose proof(Yap _ _(proj1 Yiq4)(suffix_cut,s)Cs(proj2 Yiq4)_ t Run)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
refine(admission_region_cache s t bs pl rows n bo arr tx log buf world item(fun _ _=>False)Pin Low Log Cache Place Gap Gl Dom Byte _(fun b len a R W _=>Keep b len a R W)).
split;[exact Active|split].
- intros h H b len R;exact(Ext h H b len(Sub b len R)).
- intros h old fresh H Bl Tr Gr q I b len x k0 R;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(Sub b len R)).
Qed.
End Pin.
End Qct1.
Module Qct2.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QcgW Qcb Qkp Qe3 QT QU QIm Qan QaJ QaM QIE Qb30 Q55 QUb Qb2n QJC Qai Qaf QJ Qab QchH QcXl QchI QY QN QG QRK Qay Qak Qco.
Import panLang.
Import extra.
Import QchJ Qcst Qcsy Qct0 Qct1.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfv "sender").
Local Abbreviation check:= (Yh guestFn_check_transaction).
Theorem price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 p ->caller_path Ye0 Yen e Yf4 p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Yel9 p tx h ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Yaw p ->exists bound,child_run Yf4 p YtI bound/\caller_path Ye0 Yen e YtI bound/\ Yaw bound/\ (w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->located_cache start bound bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(YRu Ye0 Yen e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")Yaew YtI eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yak p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb30.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb30.Yele p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)).
}
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_cached_tail input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key h value D U P Out Here Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce(Ycc p en eq_refl Links))as(next&last&Visit&End&Final&Send&Sm&Lm&Cm&Live&FirstCache).
pose proof Empty as(_&Htx&_).
destruct(YioS input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Live)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].
split;[exact(Ycc last bound Final Sz)|].
intros Log Cache.
change(located_cache start(Yj z)bs pl rows n bo arr tx log buf).
rewrite Final.
exact(suffix_located_cache input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Here Visit)Floor Log Low Buf Code Tx Lm Cm End(FirstCache Log Cache)).
Qed.
End Pin.
End Qct2.
Module Qct3.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQD QfJ QcQE Qbw Qcb Qkp QU6 Qe3 QZ QT QU Qdj QIm Qan Qbj Qah QaJ QaM QQ QIE Qb32 Q8l Q55 QUb Qb33 QVw QxO QJC Qac Qai QJ QcXl QY QN QG QRK Qay Qak Qx8 Qco.
Import panLang.
Import extra.
Import QchK Qcst Qcsy.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(Yfv "acct").
Theorem second_account_cached_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:let regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YtI p ->caller_path Ye0 Yen e YtI p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YD bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcK bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Yaw p ->exists bound,reached YtI p Yqg bound/\ caller_path Ye0 Yen e Yqg bound/\ Ya bound(strlit "sender")key/\YcK bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\Yaw bound/\ (w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->located_cache start bound bs pl rows n bo arr tx log buf) /\ (forall storage,w2n tx+72<=w2n storage ->Yil tx storage p ->Yil tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Qb33.shape_checks as(First&Pure&Slots&Shape).
destruct(Yw0 mark Ye0 _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y9u _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yyx _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YRu Ye0 Yen e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]Yqg eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto].
}
rewrite(proj1 Ms)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YFA input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(YIp p s Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Links)as Live.
destruct(YiIk input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce(Ycc s en eq_refl Live)Q Name Run ltac:(lia))as(Lz&Cz&LinksZ).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(Ycc z(set_var(strlit "acct")value(set_locals(locals s)z))eq_refl LinksZ)|]]].
split.
- intros Log Cache.
pose proof(located_cache_data start p s bs pl rows n bo arr tx log buf c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbj.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key nib value regions D U P Out Here Nib Nlo SB ltac:(lia)Log Low Buf ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Run ltac:(lia)Lc).
- intros storage Above Empty.
assert(Ee:Yil tx storage en).
{ change(Yil tx storage s);unfold Yil,Yep,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty.
}
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End Pin.
End Qct3.
Module Qct4.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QRA Qcb Qe3 QZ QU QIm Q8c Qan Qbo Qah QbCu QaE Qd1 QaM QQ QcY Qd2 QIE Q55 QUb Qb33 QVw QVb QJC Qai QoN Qaf QJ QbX QTS QL9 QcXk Qcgs QY QN Qat Qgu QG Qay Qae Qak QchG Qcst Qcsv Qcsx.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Definition edit_cut:=before_mark Ye0 Yqg.
Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(Qd2.callees edit_cut).
Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.
Local Opaque evaluate guestAst Yi.
Theorem admission_edit_cache input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let base:=Ynx(YpM bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out Yf4 price ->reached Yf4 price Yqg s ->caller_path Ye0 Yen e Yqg s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned base key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yip2 start lower ->YcK bs pl rows n bo arr tx log buf base s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->Yil tx storage s ->YeG tx log s -> (forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya6 start world) ->admission_cache s bs pl rows n bo arr tx log buf ->admission_cache e bs pl rows n bo arr tx log buf/\YeG tx log e.
Proof.
intros base D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above LowJ EndJ Edits Layout Scan Root Links Work(world&item& (Pin&Low) &Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &nib&K&Nib).
assert(Digits:Yif start world).
{ intros w Hw;unfold Yn in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig.
}
set(regions:=Yiav bs world item base).
assert(Cover:forall b len,regions b len ->w2n world<=w2n b).
{ pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
intros b len[[[_ High]|[-> ->]]|[(-> &_)|(Seg&_)]];try lia.
pose proof(Yt3 _ _ _ Ready _ _ Seg);lia.
}
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)].
}
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price Site)))as Cs.
destruct(Yiou input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Query Sender Above ltac:(intros en w At W NB b len O;rewrite(Ykt input ctxt s0 k out en _ D Out At)in W;change(FLOOKUP(globals(YcJ start))YaG=Some(ValWord w))in W;rewrite K in W;injection W as<-;specialize(Cover b len O);lia)ltac:(intros u v rv At _ _ Run _ b len x O InX;apply(YfJj input ctxt s0 k u v world rv D Digits(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Price At))Run);specialize(Cover b len O);unfold YC in InX;lia)ltac:(lia)EndJ ltac:(intros balance u v r R JU Arg((Active&Ext&Apart) &Su&Ru)Run Time LogEnd Words;refine(Edits out price u v balance r bs pl rows n bo arr tx log buf cell dir floor key storage Out Price R Bo JU _ SB Bs Arr Floor Tx Cell Buf Code Fit Q Arg _ Su Above Ru Run Time LowJ LogEnd); [intros en w At W NB b len[[_ Hi]|[-> ->]];lia|split;[exact Active|split;[intros h H b len O;exact(Ext h H b len(or_introl O))|intros h old fresh H Bl Tr Gr q I b len x k0 O;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(or_introl O))]]]) (conj(Yiaw s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)(conj Scan Root))Links)as((Le&_) &Result&Keep).
split;[|exact Result].
destruct(YAD _ _ _ _ _ Path)as(last&Run&Fr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(admission_region_cache s e bs pl rows n bo arr tx log buf world item base Pin Low ltac:(lia)Cache Place Gap(Yiq3 s e Cs Path)_ _ Le Keep).
- rewrite<-(f_equal memaddrs Fr:memaddrs last=memaddrs e);exact Dom.
- rewrite<-(f_equal be Fr:be last=be e);exact Byte.
Qed.
End Pin.
End Qct4.
Module Qct5.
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
Import Parameters.
Import Qcq Qcgb QcHs QgF Qcb Qez Qas Qkp Qag QU Qaw QIm QcFC QaW Qah QaJ Qa7 Qbg QaM QQ Q8N QcFD Q55 QUb QcEh Qb2n Qun Qai QcFJ Qoy Qaf Qc4 QJ QL9 Qcgr QchG Qcgs QcXl QchJ QchK QY QN QbXr QG Qak Qco QchL Qcst Qcsy Qct2 Qct3 Qct4.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start pre m e first lower bs pl rows n bo arr ws cells ->caller_path(Yfv "price")Yf4 p(Ydn false)m ->caller_path Ye0 Yen e Yf4 p ->Yaw p ->Yip2 start lower -> (forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->located_cache start p bs pl rows n bo arr tx log buf) ->exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\ located_cache start e bs pl rows n bo arr tx log buf/\YeG tx log e.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail PriceLinks Edits SeedCache.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y1B start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUr start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcEh.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc3 Yim _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(YelD input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhkc input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)as(bound0&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.
destruct(price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs PriceLinks)as(bound&Edge0&_&Links&PriceCache).
assert(E:bound0=bound)by exact(YioX p bound0 bound(YJ _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(second_account_cached_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupCache&LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root Yf4 p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(reached_trans _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YJ _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)FromPre));exact Bo.
}
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")Ydx Yaf=true)FromPre));exact Journal.
}
destruct(YYM start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&ScratchEnd&LogEnd&Names).
destruct(Names _ _(reached_root Yf4 p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.
set(regions:=Ynx(YpM bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_&_&_&_&_&_&_&_&Bq&Tq&_) &_).
pose proof(Ywd input ctxt s0 k out _ q bs scratch D Ro(reached_trans _ _ _ _ _ _ Site Second)Bq(proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(Yip1 pre m q bs tx log PreCode Fresh(reached_trans _ _ _ _ _ _ A Second)Bq Tq ltac:(lia)Mq)as Old.
destruct(LookupCache ltac:(lia) (PriceCache ltac:(lia) (SeedCache tx log buf Journal Name Group)))as(Work&Cache).
destruct(admission_edit_cache input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(lia)ltac:(lia)Edits Lq Cq Eq(conj Mq Old)Work Cache)as(Result&Live).
exists tx,log,buf;split.
- destruct Result as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&_&Te&_) &_);exact Te.
- refine(conj(proj1(Names _ _(cut_path_reaches _ _ _ _ _ Tail)))(conj(conj _ Result)Live)).
intros w W;apply Work;rewrite<- (Yiq3 q e(YJ _ _(YJ _ _(proj1 M)_ _ Rp)_ _ Second)Final);exact W.
Qed.
End Pin.
End Qct5.
Module Qct6.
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
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QcD QZ Qpv Qan Qun QbG QbX QvE QN Qat Qau QG Qae Qct QT Qcb Qcc QJ QeJ Qcst Qcsu.
  Section Pin.
Context {pin:CachePin}.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma catalog_entry_prior input ctxt s0 k init p pre bs bo arr pl rows n cell log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas init ->reached Yas init p pre ->YbT pre bo arr pl rows n bs cell ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) -> (forall world item,Ya6 start world ->(exists hp,Yn pre hp/\Yb0 pre hp world item) ->cache_pin world item) ->YdS start pre bs arr ->prior_cache start pre bs bo arr log.
Proof.
intros D start Init To Cat J Pins(hp&world&item&H&Work&Cache&Place&Gap).
pose proof(Pins world item Work(ex_intro _ hp(conj H Cache)))as Pin.
destruct Cat as((B&_) & (idx&Journal) &Indexed&top&directory&parts&records&zones&keybuf&floor&_&_&_&_&_&Code&_).
destruct Journal as(_&key&log0&_&_&_&K&J0&_&_&Before&End&After&_).
rewrite J in J0;injection J0 as<-.
destruct Indexed as(hp0&log0&buf&old&r0&H0&J0&_&_&_&_&Bl&Group&_).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
pose proof(Ywd input ctxt s0 k init _ pre bs key D Init To B K)as Order.
exists hp,world,item,old;refine(conj H(conj(conj Pin Work)(conj Cache(conj Place(conj _(conj Bl _)))))).
- intros b len Seg;destruct(Gap b len Seg)as[Low|[High _]];unfold YU;lia.
- split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Away);split;[exact Ready|].
intros b len c size Region Sg.
pose proof Work as(Low&_).
pose proof(YlI pre hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache b len Region)as(L&_).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c size).
{ apply Away;[unfold YEo,YbC;right;right;right;right;right;auto|exact Sg].
}
unfold YU in Prefix|-*;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Region as[(-> & ->)|Seg].
+destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->;lia.
+destruct(Gap b len Seg)as[Early|[_ Late]];[lia|exact(Late hp old Bl(fun q InQ=>proj1(proj1 Group q InQ))r I c size Sg)].
Qed.
End Pin.
End Qct6.
Module Qct7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaw QaJ Qai Qab Qan QQ QG QN QT Qac Qag Qln QuD Qxa Qat Qcc.
Import Qiz.
Import QbO Qa8 Qau QaT Q2B QcA Qcy QBs Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QJ SiteTracker QG QQ QN QT QY Qaw Qai Qae.
Import Qan Qag QbY Qak Qac Qc7 Qgn QaM Qab QXc.
Import Qav QaP Qkp.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qat Qau QeJ Qct QBs QDo Q3h.
Import Qas QHR QbM Qbs Q2h QTy Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qa7 Q3Q Q2T QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm QVJ Qdu QIg Q5u Q5R Q4Z QvE Q3A QcD Q3J QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QJ5 Q3D QYS QSr QZ7 QEA QZp QCd QcsU QcA Qa5 Qc4 Qw3.
Import alist.
Import QpK QR3.
Import words alignment.
Import QdB Qan Qah Qai QQ QG QN QJ QY Qae QbO QcA QaT Qau Qat Qas Qab Qac QcX QaP Qaw QT QaJ.
Import QaM ProtectedGlobal Qak QEm.
Import Qkp QHm Qiz Qc4 QbY Qcc Qag Qa7.
Import extra.
Import SiteTracker QbL.
Import QIm Qag Qa7 QqP Qaw Qah QaJ Qab Qiz QaM Qa5 Qas QG QN QT QJ QQ Qac QY Qae.
Import QHm Qak Qcc Qai QbY Qc4 Qav QcA.
Import QcsX QcsY QcsV.
Import QcHs QcgR Qg2 QeJ QRp QbX Qct QcD Qch4 Qch0 QvC QfT QhU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example transaction_heap_mark:forallb(YaF QUQ.Ywh Qc7.writer_family)(functions guestAst)=true/\ forallb(YaF QUQ.Ywh YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem YjM9 input ctxt s0 k lower en site e bo arr pl rows n bs c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->reached Yaf en YcQ site ->YCZ start site e lower ->YbT en bo arr pl rows n bs c ->YdS start en bs arr ->YcO en bs ->forall world item,Yaz site world item ->Yaz en world item.
Proof.
intros D start U P Root Hit((pr&md&PreAt&FreshS&_&ToSite&Te&_&Warming&KeepW) &pre&m&first&bs1&pl1&rows1&n1&bo1&arr1&ws&cells&Path)Cat Cache Link.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof Path as(RootP&Fresh&Route&Cut&Mf&Prior&Receipt&Encoded&Sponge&Ex&Cells& (Out&Cats) &Ptr&Gap).
pose proof Ex as(cell&InC).
assert(PreSite:reached Yaf pr YcQ site).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact FreshS]|exact(cut_path_reaches _ _ _ _ _ ToSite)]. }
pose proof(YjLa start en pr site M Root PreAt Hit PreSite)as<-.
destruct Warming as((eh&top&Eh&Tsc&Span0) &WarmPath&DomW&ByteW&KeysW).
pose proof(cut_path_reaches _ _ _ _ _ Route)as ToE.
assert(PreAgain:reached Yaf pre YcQ site).
{ eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(reached_trans _ _ _ _ _ _ ToE WarmPath). }
pose proof(YjLa start en pre site M Root RootP Hit PreAgain)as<-.
assert(FreshSame:m=md)by(rewrite Fresh in FreshS;now injection FreshS).
subst md.
pose proof(Yay _ _ _ _ ToE)as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tp.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call en)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock en)by lia.
pose proof(proj1(proj1(Cats cell InC)))as G.
pose proof(proj1(proj1 Cat))as G1.
rewrite G1 in G;injection G as<-.
assert(arr1=arr).
{ pose proof(proj1(proj2 Cat))as(i1&h1&k1&l1&w1&t1&_&_&_&_&_&_&_&_& (B1&_&_&F1) &_).
pose proof(proj1(proj2(Cats cell InC)))as(i2&h2&k2&l2&w2&t2&_&_&_&_&_&_&_&_& (B2&_&_&F2) &_).
rewrite B1 in B2;injection B2 as<-.
destruct(F1 56 arr(or_introl eq_refl))as(_&_&C1);destruct(F2 56 arr1(or_introl eq_refl))as(_&_&C2).
rewrite C1 in C2;now injection C2. }
subst arr1.
destruct(YS7 _ _ start en lower ProofBatch0128.QcXQ.transaction_output_observer M Base U P Root Time)as(other&init&BoEn&Init&Ptr0&To).
pose proof(YhqV start en m e first lower bs pl1 rows1 n1 bo1 arr ws cells M Base U P Path Link)as LiveIndex.
destruct(YioJ input ctxt s0 k en m e first lower bs pl1 rows1 n1 bo1 arr ws cells D U P Path LiveIndex)as(p&Head&Tail&Tpr&Live).
pose proof(proj1(proj2 Cat))as(i1&h1&k1&l1&w1&t1&Hh&AlH&_&_&_&_&_&_& (_&_& (q&Hq&Rq) &_) &_).
assert(Low0:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(AlEn:forall hp,Yn en hp ->aligned 3 hp).
{ intros hp Hp.
destruct(YCH QUQ.Ywh(proj1 transaction_heap_mark) (proj2 transaction_heap_mark)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)start en Yaf M Base ltac:(vm_compute;reflexivity)Root)as(q1&Hq1&_&_&Al).
pose proof(eq_trans(eq_sym Hp)Hq1)as E;injection E as<-;exact Al. }
set(pin:=(fun w it=>Yaz en w it):Qcst.CachePin).
assert(Pinned:forall world item,Ya6 start world -> (exists hp,Yn en hp/\Yb0 en hp world item) ->Yaz en world item).
{ intros world item(Lw&_) (hp&Hp&Wc);exists hp.
split;[exact Hp|split;[exact(AlEn hp Hp)|split;[|split;[|exact Wc]]]].
- pose proof(eq_trans(eq_sym Hp)Hq)as E;injection E as<-;exact(proj2 Rq).
- exact(N.le_trans _ _ _ Low0 Lw). }
pose proof(@Qcsz.fresh_cache_price_at pin input ctxt s0 k e lower en m first bs pl1 rows1 n1 bo1 arr ws cells p D U P Path(fun tx log buf J Name Active=>@Qcsu.prior_cache_allocate pin start en m lower bs pl1 rows1 n1 bo1 arr tx log buf M Base U P At Time Fresh(@Qct6.catalog_entry_prior pin input ctxt s0 k init _ en bs bo1 arr pl1 rows1 n1 cell log D Init To(Cats cell InC)J Pinned Cache)Active)Head Tail Tpr Live)as Price.
destruct(@Qct5.admission_to_environment_cache pin input ctxt s0 k en m e first lower bs pl1 rows1 n1 bo1 arr ws cells p D U P Path Head Tail Live(YipK input ctxt s0 k lower D U P YipQ)Price)as(tx&log&buf&Ts&J& (_&world&item& (LivePre&LowW) &CacheE&_&_&Lay) &_).
pose proof Lay as(Active&_).
pose proof Active as(he&os&fs&He&_&Lim&_&TxH&_).
pose proof(eq_trans(eq_sym He)Eh)as Eq0;injection Eq0 as<-.
assert(Me:mapped e)by exact(path_mapped _ _ _ _(YI _ _ _ _ Fresh(path_mapped _ _ _ _ M At))ToE).
assert(World:FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws"))by exact(proj2(Yai(strlit "ws")_(proj1 ws_pointer_after_init)QIm.Yen _ _ _(proj1 Me) (ltac:(vm_compute;reflexivity):keeps_key(strlit "ws")Ydx QIm.Yen=true)WarmPath)).
pose proof LivePre as(_&_&_&_&Lo&_).
assert(CacheS:Yb0 site top world item).
{ refine(YiZ e site tx top world item CacheE ltac:(lia)World DomW ByteW _).
intros b len a Rg In;pose proof(YlI e tx world item Lo CacheE b len Rg)as(F1&F2&F3).
pose proof CacheE as(_&_&_&WT&Ready).
assert(Sp:w2n world<=w2n b).
{ destruct Rg as[(-> & ->)|Seg];[lia|pose proof(Ydo e tx item b len Ready Seg);lia]. }
unfold YC in In;apply(KeepW he);[exact Eh|lia|lia]. }
intros w' item' (hs&Hs&_&_&_&Wc').
pose proof(eq_trans(eq_sym Tsc)Hs)as E;injection E as<-.
pose proof CacheS as(N1& (_&S1) &_&_&R1);pose proof Wc' as(N2& (_&S2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite S1 in S2;injection S2 as Addr.
pose proof(Ya9 site top top item item'(YaQ _ _ _ R1)(YaQ _ _ _ R2)Addr)as<-.
exact LivePre.
Qed.
End Qct7.
Module Qct8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaa Qaw QaJ Qai Qab QQ QG QN QT Qac Qag Qln QsH QuD QfQ Qxa Qb8 Qre Qat.
Import Qiz.
Import QbO Qa8 Qau QaT Qb2 Q2B QcA Qcy QBs QGi Q3i.
Import lemmas.
Import SourceSemantics Parameters.
Import Qah QeL QJ SiteTracker QU QG QQ QN QT QY Qaw Qai Qae.
Import Qcb QgF Qag Qaa QbY Qak Qac Qc7 Qgn QaM Qab QXc.
Import QaZ QGi QaP.
Import QY1 ProtectedGlobal.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qat Qau QeJ QBs QDo Q3h.
Import Qas QHR Qkf QbM Qbs Q2h QTy Q4R Qa5 ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3Q QcB Qj5 Q4v QUk Q5g QzH Qwr QzI.
Import alignment.
Import Q44 Q5b QEm Q42 Q1N Q4C QVJ Qdu QIg Q5u Qp9 Q5R Q4Z QcD Q3J QFk QyC QQA QTc QhP QcO Qmq Qpf QU4 QlD QFA QJ5 Q3D QYS QSr QZ7 QEA Qt9 QHL Qk7 QZp QCd QcsU QcA Qa5.
Import alist.
Import QoW.
Import words alignment.
Import QdB Qah Qai QQ QG QN QJ QY Qae QbO QcA QaT Qau Qat Qas Qaa Qab QU Qac QaP Qaw QT QaJ.
Import Q7Z Q7f QaM Qb2 ProtectedGlobal Qak QEm Qbx.
Import Q8J QHm Qiz Qp9 QbY QgF Qag.
Import extra.
Import Qb2y Q5r SiteTracker QbL Qcb.
Import QXx Qag QqP QU Qaw Qah QaJ Qab Qiz QaM Qa5 Qas QG QN QT QJ QQ Qac QY Qae.
Import QHm Qak Qai QbY QgF QcA.
Import QcsX QcsV.
Import Qg2 QeJ QRp QcD QvC Qct7 Qcsq QEA Q74 QSr Qwr Qcss QCd QzI QV6 QzH Qcef QnI QlL QsH Qms QHG QfQ QbXu Q9x Qcsp QAF QaX Qb68.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YjMA input ctxt s0 k lower en bo env:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->w2n(env+n2w 32)%w+8<=w2n bo.
Proof.
intros D start U Pv En Cut Bo Env.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct(YS7 _ _ start en lower ProofBatch0128.QcXQ.transaction_output_observer M Base U Pv En Cut)as(bo' &out0&BoEn&Out&_&Under).
destruct(YIM start en M En)as(initial&head&ordinal&ls0&val&last&Init&ToEn&_).
pose proof(Yay _ _ _ _ ToEn)as Te.
destruct(YgP5 input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b&Rb&Route&Loop).
pose proof(YdH _ _ _ _ _ Route)as ToInit;pose proof(Yay _ _ _ _ ToInit)as Ti.
destruct(YXZ start b lower M Base U Pv Rb ltac:(lia))as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tb.
destruct(YYg input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be&hp&Be&Hp&Room&_).
pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst&BoB).
pose proof(reached_trans _ _ _ _ _ _ ToInit ToEn)as ToEntry.
pose proof(proj2(Yai _ _ environment_name_checked _ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "be")Yn6 Ylt=true)ToEntry))as E1.
pose proof(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _(proj1 Mfs) (eq_refl:keeps_key(strlit "bo")Yn6 Ylt=true)ToEntry))as E2.
rewrite E1,BeB,Be in Env;injection Env as<-;rewrite E2,BoB in Bo;injection Bo as<-;exact Room.
Qed.
  Theorem YjMB input ctxt s0 k lower en b pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaf en ->lower<=clock en ->exists out,reached QG.entry_call start Yas out/\lower<=clock out/\Ya out(strlit "pl")pl/\reached Yas out Yaf en.
Proof.
intros D start U P At Pl En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YIM start en M En)as(initial&head&ordinal&ls0&val&last&Init&ToEn&_).
pose proof(Yay _ _ _ _ ToEn)as Te.
destruct(YgP5 input ctxt s0 k initial lower D M(Yac _ _ _ D)U P Init ltac:(lia))as(b1&Rb&Route&_).
change(reached QG.entry_call start YaO b1)in Rb.
pose proof(Yfo start b b1(proj1 M)At Rb)as<-.
destruct beacon_payload_route as(Way&Slot).
destruct(YeW _ _ _ _ start b Way(proj1 M)At)as(out&Visit&Path).
pose proof(YL0 _ _ _ _ _ _ _ Way Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
pose proof(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Route)ToEn))as To.
exists out;split;[exact Visit|split;[pose proof(Yay _ _ _ _ To);lia|split;[unfold Ya in*;rewrite<-Keep;exact Pl|exact To]]].
Qed.
  Lemma YjMC(start en:S) (bs arr pl w:word 64)q(a:word 64):YdS start en bs arr ->Yaz en w q ->w2n pl+64<=w2n w -> (w2n a+8<=w2n pl+64 \/(w2n bs<=w2n a/\w2n a+8<=w2n arr+128) \/ (exists b len,YC b len a/\(w2n bs<=w2n b \/w2n a+8<=w2n bs) /\ forall c k,YV q c k ->w2n arr+128<=w2n c ->YU b len c k) /\w2n bs<=w2n a) ->forall c k,YV q c k ->YU a 8 c k.
Proof.
intros(hp&w1&q1&Hp&_&Wc&_&Gap) (h&Hh&_&_&_&Wq)PlW Place c k Sg.
assert(h=hp)by(unfold Yn in Hh,Hp;rewrite Hh in Hp;now injection Hp);subst h.
assert(E:q1=q/\w1=w).
{ pose proof Wc as(N1& (_&A1) &_&_&R1);pose proof Wq as(N2& (_&A2) &_&_&R2).
rewrite N1 in N2;injection N2 as<-;rewrite A1 in A2;injection A2 as Addr.
split;[exact(Ya9 en hp hp q1 q(YaQ _ _ _ R1)(YaQ _ _ _ R2)Addr)|reflexivity]. }
destruct E as(-> & ->).
pose proof Wq as(_&_&_&Tab&Ready).
pose proof(proj1(Ydo en hp q c k Ready Sg))as Lo.
destruct Place as[A|[(A&B)|((b&len& (I1&I2) &_&Out) &A)]].
- unfold YU;lia.
- destruct(Gap c k Sg)as[X|(X&_)];unfold YU;lia.
- destruct(Gap c k Sg)as[X|(X&_)];[unfold YU;lia|].
pose proof(Out c k Sg X);unfold YU in*;lia.
Qed.
  Theorem YjMD(s:S)hp dir parts records zones index:YcW s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->YaD s hp index ->YiB s(Yc2(Yic s)) ->forall b len,YjLp s dir parts(Yt6 s hp dir)zones index b len ->Yic s b len.
Proof.
intros Den Nm Ready Seed b len(h&H&Pc).
pose proof(proj1 Den)as H0;pose proof(proj1(proj2 Den))as Name.
assert(h=hp)by(unfold Yn in H,H0;rewrite H in H0;now injection H0);subst h.
destruct(Seed hp dir H Name)as(h&ps&rs&zs&Alt&Read&Idx&_).
pose proof(proj1 Alt)as H1.
assert(h=hp)by(unfold Yn in H,H1;rewrite H in H1;now injection H1);subst h.
destruct Pc as[Pc|Sg];[exact(proj2(Read _ _(YH0 _ _ _ _ _ _ _ _ _ _ Alt Pc)))|exact(proj2(Idx index Nm Ready _ _ Sg))].
Qed.
  Theorem YjME input ctxt s0 k lower en site e env fee hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (exists out,reached QG.entry_call start Yas out/\lower<=clock out/\Ya out(strlit "pl")pl/\reached Yas out Yaf en) ->reached QG.entry_call start Yaf en ->reached Yaf en YcQ site ->lower+1<=clock site ->YCZ start site e(lower+1) ->YcO en bs ->YJ5 start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs en ->Yn en hp ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals en)(strlit "be")=Some(ValWord env) ->w2n bs<=w2n(env+n2w 32)%w -> (forall b len,X b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n hp/\Yic en b len) ->forall a,Y5Y pl bo raw stable(fun p v=>fee_kept env fee p v \/(exists b len,X b len/\YC b len p) /\v=memory site p)a ->YjM0 site a.
Proof.
intros D start U P(out&Out&Tout&Pl&Under)At Hit Ts Admit Link Ready Hp PlBs BsBo BoArr Bo Env EnvLow Xout a Wa world q LvS c0 k0 Sg.
pose proof Ready as(Cache&h&_&Vat&_).
pose proof(proj1 Vat)as Hh.
assert(h=hp)by(unfold Yn in Hh,Hp;rewrite Hh in Hp;now injection Hp);subst h.
pose proof(proj1(proj2 Vat))as Cat.
assert(U1:YB QG.entry_call start(lower+1))by(intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia))).
assert(P1:YA QG.entry_call start(lower+1))by(intros tag s sc fr A T;exact(P tag s sc fr A ltac:(lia))).
pose proof(YjM9 input ctxt s0 k(lower+1)en site e bo arr pl rows n bs c D U1 P1 At Hit Admit Cat Cache Link world q LvS)as Lv.
pose proof(Yild input ctxt s0 k lower out pl Yaf en world q D U P Out Tout Pl Under Lv)as PlW.
assert(Ten:lower<=clock en)by(pose proof(Yay _ _ _ _ Hit);lia).
pose proof(YjMA input ctxt s0 k lower en bo env D U P At Ten Bo Env)as EnvHi.
refine(YjMC start en bs arr pl world q a Cache Lv PlW _ c0 k0 Sg).
pose proof Vat as(_&_&_&_&_&_&_&_& (VLow&_) &Clear).
pose proof Lv as(h&Hl&_&_&_&Wc).
assert(h=hp)by(unfold Yn in Hl,Hp;rewrite Hl in Hp;now injection Hp);subst h.
pose proof(w2n_lt arr)as Aarr;pose proof(w2n_lt bs)as Abs.
assert(BoCase:forall off,off<=72 ->a=(bo+n2w off)%w ->w2n bs<=w2n a/\w2n a+8<=w2n arr+128)by(intros off O ->;rewrite Yo by lia;lia).
assert(PlCase:forall off,off<=56 ->a=(pl+n2w off)%w ->w2n a+8<=w2n pl+64)by(intros off O ->;rewrite Yo by lia;lia).
pose proof(fun b len=>YjJ4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len Vat)as Fit.
assert(Head:forall l,Yh6 raw rdata rcap stable sdata scap l 24 ->header_word l a -> (exists b len,YC b len a/\(w2n bs<=w2n b \/w2n a+8<=w2n bs) /\ forall c1 k1,YV q c1 k1 ->w2n arr+128<=w2n c1 ->YU b len c1 k1) /\w2n bs<=w2n a).
{ intros l In(off&O& ->);pose proof(VLow l 24 In);pose proof(Fit l 24 In);pose proof(w2n_lt hp).
assert(B:off<=16)by lia.
assert(E:w2n(l+n2w off)%w=w2n l+off)by(apply Yo;lia).
split;[|rewrite E;lia].
exists l,24;split;[unfold YC;rewrite E;lia|split;[left;lia|]].
intros c1 k1 S1 Hi;exact(Clear world q Wc c1 k1 S1 Hi l 24 In). }
destruct Wa as[E|[E|[E|[E|[E|[E|(v&E)]]]]]].
- destruct E as[E|[E|[E|[E|[]]]]];symmetry in E;[left;exact(PlCase 48 ltac:(lia)E)|left;exact(PlCase 56 ltac:(lia)E)|right;left;exact(BoCase 56 ltac:(lia)E)|right;left;exact(BoCase 64 ltac:(lia)E)].
- right;left;exact(BoCase 32 ltac:(lia)E).
- right;left;exact(BoCase 40 ltac:(lia)E).
- right;left;exact(BoCase 72 ltac:(lia)E).
- right;right;exact(Head raw ltac:(left;auto)E).
- right;right;exact(Head stable ltac:(right;right;left;auto)E).
- destruct E as[(-> &_)|((b&len&In&Wi) &_)].
+right;left;lia.
+destruct(Xout b len In)as(X1&X2&X3);right;right;split.
*exists b,len;split;[exact Wi|split;[left;lia|intros c1 k1 S1 _;exact(X3 world q Lv c1 k1 S1)]].
*unfold YC in Wi;lia.
Qed.
End Qct8.
Module Qct9.
Import QdJ Q58 Qc0 Qvu.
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
Import list.
Import pan_commonProps.
Import QaC QcD Q8M Qcb Qas QT QU Qcc QjT Qa4 QaG Qbq QaR QaH Qai Qd7 QJ QaV Qab Qer QeJ Qha QoF QfY Qcd Qfv Qb1 QY QN QG Qay Qco Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcYc Qcoj.
Theorem YjMF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first last tailfin result(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbT sys bo arr pl rows n bs cell ->YdS start sys bs arr ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->Ykr launch child ->Yc8 launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->Yoe head ->Y4G head ->YI1 head ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->YiNT start head lower bs tx msg fence first Live ->YiNU start head lower bs pl rows n bo arr tx log buf msg fence first Live -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->live_history Live head x/\Yaw x) ->evaluate(driver,head)=(Some(panSem.Return result),last) ->Yj tailfin=Yj last ->Ykn tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ exists x ws item,Qbq.driver_prefix head x/\Yan Yar x=true/\ clock last<clock x/\(Ycb x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YLa x tailfin tx/\Yb7 tailfin tx) /\Yaz x ws item/\Yaz tailfin ws item/\ YibM x tailfin tailfin bs pl rows n bo arr tx log buf msg fence first/\ Yj32 x tailfin bs arr tx msg fence first ws item.
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr Packets Steps Ready Drive End.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))as Path.
pose proof(YaP _ _ _ _ Path)as Time;rewrite Run,Drive in Time;cbn[snd]in Time.
destruct(Yicr input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(_&Init).
destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(Yj33 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(w2n tx)Live last tailfin result D(reached_trans _ _ _ _ _ _ Sys Path) (conj Before(conj JEnd(conj Gap(conj Arr Arr))))Init Packets Steps Ready Drive ltac:(lia)End).
Qed.
End Qct9.
Module QctA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QcD QoA QeP QZ QbU Qaa Qbpn QKn Qer QaQ Qat Qau Qae Qfg.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
  Theorem YjMG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first packet(stop:word 64):let base:=YS bs pl rows n bo arr tx log builder fence first in Y7 s bs tx msg fence first(Yaj base packet stop) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) -> (forall k,List.In k YrX ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall ws item,Yaz s ws item ->forall b len,YV item b len ->YU b len packet 96) ->Ykn s bs pl rows n bo arr tx log builder msg fence first ->Ykn t bs pl rows n bo arr tx log builder msg fence first/\ (forall w q,Yaz t w q ->Yaz s w q).
Proof.
intros base RT Packet End D Byte Keep Keys World Gap(ws&item&G&Placed&Live&Tables).
pose proof RT as(h&old&fresh&warm&_&_&_&Bl&Tr&Msg&_).
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
specialize(Gap ws item Live).
enough(Both:Yaz t ws item/\Ykn t bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact(proj2 Both)|].
intros w q Q;destruct(live_cache_unique t ws item w q(proj1 Both)Q)as(-> & ->);exact Live. }
destruct Live as(hp&H&A&Cap&Low&Cache).
pose proof Cache as(_& (_&Slot) &_&Room&_).
destruct Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Final:Yaz t ws item).
{ exists hp;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|].
refine(conj A(conj Cap(conj Low(YiZ s t hp hp ws item Cache(N.le_refl _)World D Byte _)))).
intros b len a Reg[L R];apply Keep;intros i I E;subst a.
rewrite Yo in L,R by lia.
destruct Reg as[(-> & ->)|Seg];[lia|specialize(Gap b len Seg);unfold YU in Gap;lia]. }
split;[exact Final|].
exists ws,item;split;[exact G|split].
- exists lo,hi;split;[exact Min|].
apply(YrK s t ws bs lo hi(Yq item)Forest Eq Room).
intros a L R;apply Keep;intros i I E;subst a;rewrite Yo in R by lia;lia.
- split;[exact Final|].
pose proof(YId s bs tx msg fence first base(fun b len=>b=packet/\len=w2n stop-w2n packet)_ RT Tables)as Both.
pose proof(Yh2Z s t bs tx msg fence first _ packet(w2n stop-w2n packet)Both(or_intror(or_introl(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Packet Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))D Byte Keep)as After.
exact(Yex t bs tx msg fence first _ _ After(fun _ _ J=>or_intror(or_intror J))).
Qed.
End QctA.
Module QctB.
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
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaC QaD Qfg Qbpo Qas QZ QT Qa2 QU Qcc Qbe QfV Qaw QbU Qa4 Qah QaJ Qbq QaR QQ QjV QcU QaH QnS Qbv Qac Qai QavW QKn QbL Qaf Qbo5 QJ QaV QKv QqK Qab Qer QeJ QctA QcYS QhJ Qfv QY QaQ QN Qat Qau QG Qay QAw QbV Qbs QXB QavM QavJ Qbqf QaS QcD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YjMH {F}(s t:state 64 F)msg ptr packet:mapped s ->Ya s(strlit "msg")msg ->YpJ s msg ->Yl s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,reached Ybe s Yco en/\evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ memaddrs t=memaddrs mid/\be t=be mid/\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\ (forall k,List.In k YrX ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros M Msg Region Cell Low Run.
destruct(Yh3r s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
assert(AllKeep:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a).
{ intros a Away.
change(memory(Yj t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(YeDg post last packet a(ValWord packet)(YJ _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yj post)a=memory(Yj mid)a);now rewrite Post. }
assert(DomT:memaddrs t=memaddrs mid/\be t=be mid).
{ destruct(evaluate_invariants _ _ _ _ Result)as(D1&_&E1&_);split.
- change(memaddrs(Yj t)=memaddrs(Yj mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(memaddrs last=memaddrs post);first[exact D1|exact(eq_sym D1)].
- change(be(Yj t)=be(Yj mid));rewrite Final;first[rewrite<-Post|rewrite Post];change(be last=be post);first[exact E1|exact(eq_sym E1)]. }
assert(KeysT:(forall k,List.In k YrX ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k)).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals(Yj mid))k);rewrite Final;first[rewrite<-Post|rewrite Post];change(FLOOKUP(globals last)k=FLOOKUP(globals post)k).
exact(YbN k _(YbK k 5)Yk0(Check k K)post last _(YJ _ _(proj1 M)_ _ ResultAt)Result). }
exists en,mid,frame,stop.
exact(conj At(conj Body(conj Message(conj Layout(conj Room(conj Span96(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT))))))))).
Qed.
Theorem YjMI input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbT sys bo arr pl rows n bs cell ->YdS start sys bs arr ->w2n bs+80<=w2n(YD bs) ->exists after tailfin child before packet msg(stop:word 64),reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys YeJ before/\ Ya before(strlit "out")packet/\Ya after(strlit "msg")msg/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ YaK(w2n packet+96)(globals after) /\ memaddrs before=memaddrs tailfin/\be before=be tailfin/\ (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\ (forall k,List.In k YrX ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(Yicg input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)as(wrapper&last&msg&fence&first&Site&Wrap&Exit&TimeW&Msg&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl&Gap0&Warm&Gaps&PrefixCache).
pose proof(Yay _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(YJC start wrapper msg lower M(Yac _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Yd25 input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YLE _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
destruct(YjMH entry returned msg ptr out Mw eq_refl Region Cell Low R)as(en&mid&frame&stop&E&Body&Name&Prefix&Room&Len&Dom&Byte&Keep&KeysR).
rewrite system_tail_shape in Post,Tail.
destruct(YaE panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
pose proof(reached_trans _ _ _ _ _ _ In E)as Visit.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
assert(U1:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E0 B;exact(U p x f args b ls sh C0 S A E0 ltac:(lia))).
assert(P1:YA QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
destruct Prefix as[Heap Top Align Span Bs Ts _ _ _].
destruct(YeEJ input ctxt s0 k lower en mid frame msg stop D U1 P1(reached_trans _ _ _ _ _ _ At Visit)Name Sized Top Align ltac:(lia)Body ltac:(lia))as(after&last0&Opened&Ret&_&Mid&_& (_&MA) &_&_&_&_&Fr&_).
exists after,last0,frame,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),out,msg,stop.
split;[exact(reached_trans _ _ _ _ _ _ Visit Opened)|split;[exact Ret|split;[exact I|split;[apply YaT|]]]].
refine(conj MA(conj Room(conj Len _))).
split;[exists stop;split;[exact(table_heap_after _ _ _ _ Fr)|lia]|].
split;[|split;[|split]].
- change(memaddrs returned=memaddrs(Yj last0));rewrite<-Mid;exact Dom.
- change(be returned=be(Yj last0));rewrite<-Mid;exact Byte.
- intros a Away;change(memory returned a=memory(Yj last0)a);rewrite<-Mid;exact(Keep a Away).
- intros key K;change(FLOOKUP(globals returned)key=FLOOKUP(globals(Yj last0))key);rewrite<-Mid;exact(KeysR key K).
Qed.
Theorem YjMJ input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after tailfin child msg(head:state 64 HostMemory.HostMemory)tx log buf fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbT sys bo arr pl rows n bs cell ->YdS start sys bs arr ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->Ya after(strlit "msg")msg ->Ykn tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (exists x ws item,Qbq.driver_prefix head x/\Yan Yar x=true/\ lower<clock x/\Yaz x ws item/\Yaz tailfin ws item) ->exists before packet,reached(Yh guestFn_process_unchecked_system_transaction)sys YeJ before/\ Ya before(strlit "out")packet/\w2n msg+176<=w2n packet/\ YaK(w2n packet+96)(globals after) /\ memaddrs before=memaddrs tailfin/\be before=be tailfin/\ (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\ (forall k,List.In k YrX ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) /\ (forall stop:word 64,w2n packet+96<=w2n stop ->Y7 tailfin bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->forall ws item,Yaz x ws item ->forall b len,YV item b len ->YU b len packet 96) ->Ykn before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yaz before w q ->Yaz tailfin w q)).
Proof.
intros D start At U P Cut Run Cat Cache Lo A T Msg Owner(x&ws&item&Pr&On&Lt&Old&New).
destruct(YjMI input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)as(a&t&c&before&packet&m&top&A2&T2&B&O&Name&Room&Len&Init&Dom&Byte&Keep&Keys).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(a=after)by exact(YPa sys a after(proj1 Ms) (reached_trans _ _ _ _ _ _ A2(Yrl a))(reached_trans _ _ _ _ _ _ A(Yrl after))).
subst a;rewrite T in T2;injection T2 as Ec Et;subst t.
unfold Ya in Name,Msg;rewrite Msg in Name;injection Name as<-.
exists before,packet;refine(conj B(conj O(conj Room(conj Init(conj Dom(conj Byte(conj Keep(conj Keys _)))))))).
intros stop Size RT Clear.
refine(YjMG tailfin before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop RT Room Size Dom Byte Keep Keys(Yh2c sys after tailfin before child Ms A T B)_ Owner).
intros w q Q;destruct(live_cache_unique tailfin ws item w q New Q)as(-> & ->).
exact(Clear x Pr On Lt _ _ Old).
Qed.
End QctB.
Module QctC.
Import QlL QdJ Q58 Qc0 QpH QcXm QBA QBv QG4 QCL Qvu QqU QZf.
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
Import list.
Import pan_commonProps.
Import QaC Q8M Qcb Qas QT QU Qcc QjT QbU Qa4 QaG Qah Qbq QaR QQ QaH Qac Qai Qd7 Qaf QJ QaV Qer QeJ QoM QctB QcYc Qha QcYW Qcd Qfv Qb1 QY QaQ QN QG Qay QbV Qco QeP Qb3 QcWy Qan QfY Qsg Qat Qfg QcD Qau QcYe Qct Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qct9.
Theorem YjMK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbT sys bo arr pl rows n bs cell ->YdS start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx -> (forall h w q,Yn sys h ->Yb0 sys h w q ->Yiv bs buf q) ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->Ykr launch child ->Yc8 launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->Yoe head ->Y4G head ->YI1 head ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->88<=w2n bs<=w2n arr ->YiNT start head lower bs tx msg fence first Live ->YiNU start head lower bs pl rows n bo arr tx log buf msg fence first Live -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->live_history Live head x/\Yaw x) ->exists before packet tailfin x,reached(Yh guestFn_process_unchecked_system_transaction)sys YeJ before/\ Ya before(strlit "out")packet/\w2n msg+176<=w2n packet/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ Qbq.driver_prefix head x/\Yan Yar x=true/\lower<clock x/\ live_history Live head x/\(Ycb x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YLa x tailfin tx/\Yb7 tailfin tx) /\ (forall(stop:word 64)(owns:word 64->N->Prop),w2n packet+96<=w2n stop ->Y7 x bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->YiYv start head lower bs pl rows n bo arr tx log buf msg fence first ->Ykn before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yaz before w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) /\ (forall v prev w q,Yaz sys v prev ->Yaz before w q ->Yo5 tx prev q) /\ YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop/\ Yom tailfin before tx packet/\ YibM x tailfin before bs pl rows n bo arr tx log buf msg fence first/\ (forall dir,Y6y bs arr tx msg fence first dir x ->YlB x dir ->YSQ x dir tx(dimword 64) ->YlB before dir/\Yok before dir tx/\ (forall area,YdG x dir area ->YdG before dir area))).
Proof.
intros D start Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr(Min&Ord)Packets Steps Ready.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
destruct(Yick input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)as((tailfin&last&result&Child&Drive&End) &_&Identity&_).
pose proof(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))as Path.
pose proof(YaP _ _ _ _ Path)as Time;rewrite Run,Drive in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
destruct(YjMF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first last tailfin result Live D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr Packets Steps Ready Drive End)as(Owner&x&ws&item&Pr&On&Lt&Pass&Old&New&Iterator&Transfer).
assert(Enough:lower<clock x)by lia.
destruct(YjMJ input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after tailfin child msg head tx log buf fence first D Sys U P Cut Run Prior Cache Lo Tail Child Msg Owner(ex_intro _ x(ex_intro _ ws(ex_intro _ item(conj Pr(conj On(conj Enough(conj Old New))))))))as(b&packet&B&O&Fit&Alloc&Dom&Byte&Write&Keys&Publish).
exists b,packet,tailfin,x;refine(conj B(conj O(conj Fit(conj Child _)))).
refine(conj Pr(conj On(conj Enough(conj(proj1(Ready x Pr On Enough))(conj Pass _))))).
intros stop owns Size RT Region Remain.
pose proof Group as(_&_&_&_&_&_&_&BT&TF&FM&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yicr input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Init).
assert(Heads:forall y,Qbq.driver_prefix head y ->Yan Yar y=true ->lower<clock y ->Yr4 start bs pl rows n bo arr tx log buf msg fence first y).
{ intros y Py Oy Ly.
destruct(Ready y Py Oy Ly)as(Hist&_).
pose proof(YYO input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site Before After Init Packets Steps y Hist Oy ltac:(lia))as Chains.
destruct(Packets y Hist Oy ltac:(lia))as(Full&Stack&Own&Order).
exact(conj Full(conj Stack(conj Own(conj Order Chains)))). }
assert(Front:w2n YG<=w2n bs).
{ pose proof Prior as((BG&_) & (old0&h0&key0&j0&owner0&tab0&_&_&_&_&_&_&_&_&_&B0&_&Sp&_) &_).
rewrite BG in B0;injection B0 as<-;exact Sp. }
pose proof(YiYw input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first D Site U P Front Before After Heads Remain)as Carry.
pose proof(YiYr after head lower packet(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys Tail))Alloc(reached_trans _ _ _ _ _ _ At Head)Carry)as Grow.
destruct Owner as(w0&q0&_&_&_&Tables).
pose proof(YiT tailfin bs tx msg fence first _ _ Tables(proj1 Pass _ RT))as Both.
assert(CacheHeads:forall y,Qbq.driver_prefix head y ->Yan Yar y=true ->lower<clock y ->exists w q,Yaz y w q).
{ intros y Py Oy Ly.
destruct(Heads y Py Oy Ly)as(((ev&rec&tail&root&stack&Exec&_&Spill&_) &_) &_&_&_&Chains).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Chains ev rec tail(conj E(conj Cur Spill)))as((w&q&_&_&C&_) &_).
exists w,q;exact C.
}
assert(Bands:forall y,Qbq.driver_prefix head y ->Yan Yar y=true ->lower<clock y ->forall w q,Yaz y w q ->Yl7 bs arr tx packet q/\Yiv bs buf q).
{ refine(Yid3 start sys head lower bs arr tx packet buf(path_mapped _ _ _ _ M Site)Min Ord BufStart BufEnd ltac:(lia)Cache BufGap Identity CacheHeads Grow). }
assert(Clear:forall y,Qbq.driver_prefix head y ->Yan Yar y=true ->lower<clock y ->forall w q,Yaz y w q ->forall c k,YV q c k ->YU c k packet 96).
{ intros y Py Oy Ly w q Q c sz Seg.
pose proof(proj1(Bands y Py Oy Ly w q Q)c sz Seg);unfold YU;lia. }
assert(Rt:Y7 tailfin bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)).
{ refine(Yex tailfin bs tx msg fence first _ _ Both _).
intros p n0[J|(-> & ->)];[left;now left|right;exact Region]. }
destruct(Publish stop Size Rt Clear)as(Own&Back).
split;[exact Own|split].
- intros w q Q;destruct(live_cache_unique tailfin ws item w q New(Back w q Q))as(-> & ->).
exact(Bands x Pr On Enough ws item Old).
- split.
{ intros v prev w q PriorCache Q.
destruct(live_cache_unique tailfin ws item w q New(Back w q Q))as(-> & ->).
destruct Identity as(v0&prev0&Seed&HeadSeed).
destruct(live_cache_unique sys v prev v0 prev0 PriorCache Seed)as(-> & ->).
exact(Yib4 head lower tx packet prev(path_mapped _ _ _ _ M Site)ltac:(lia) (ex_intro _ v HeadSeed)CacheHeads Grow x Pr On Enough ws item Old). }
split;[exact(conj Rt(conj Dom(conj Byte(conj Write Keys))))|].
split.
{ refine(Y6o tailfin b bs tx msg fence first _ packet(w2n stop-w2n packet)Rt(or_intror(conj eq_refl eq_refl))ltac:(lia)Fit ltac:(pose proof(w2n_lt stop);lia)Dom Byte Write Keys). }
split;[exact(YibN x tailfin b _ _ _ _ _ _ _ _ _ _ _ _ Iterator Back)|].
intros dir Reads Layout Zone.
destruct Own as(w&q&_&_&LiveB&_).
destruct(live_cache_unique tailfin ws item w q New(Back w q LiveB))as(-> & ->).
exact(Transfer dir b packet Reads Layout Zone LiveB ltac:(lia)ltac:(pose proof(w2n_lt stop);lia)Dom Byte Write Keys).
Qed.
End QctC.
Module QctD.
Import Qji QlL QdJ Q58 Qc0 QpH QBA QBv QG4 QCL Qvu QqU QZf.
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
Import list.
Import pan_commonProps.
Import QaC Qb3 Q8M Qcb Qas QT QU Qdv Qcc QjT Qan Qa4 Qah Qbq QaR QQ QaH Qai Qd7 QJ Qer QeJ QcYc QcYd QcWz QpG QmB QhP Qha QdX QoF Qqn QcTn Qp1 Qja Qcd Qfv Qb1 QY QaK QaQ QN QG Qay QbV Qco Qei Qoo QaG Qab Qf1 Qlr Qac Qq3 QlH QoM QfY Qsg QcD Qct Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qot QctC.
Theorem YjML input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns(Live Extra:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbT sys bo arr pl rows n bs cell ->YdS start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx -> (forall h w q,Yn sys h ->Yb0 sys h w q ->Yiv bs buf q) ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->Ykr launch child ->Yc8 launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->Yoe head ->Y4G head ->YI1 head ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->88<=w2n bs<=w2n arr ->YkO head lower Live ->YjB head msg owns -> (forall x,reached driver head Yb8 x ->YbF x log) -> (forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) -> (forall x,live_history Live head x ->Yan Yar x=true ->lower<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first Live x) ->Yrp start lower ->Y1M start lower ->YiLp head lower bs tx msg fence first Live ->YgY start(high+1) ->YwN start high -> ((forall x,live_history Live head x ->Yan Yar x=true ->high+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdU Live head a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf5 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdU Live head a lower ->Yf5 sel a) -> (forall last,live_history Live head last ->lower<clock last ->Y7Z head(clock last-1)) ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->live_history Live head x/\Live x/\Extra x) -> (forall x,live_history Live head x ->Yan Yar x=true ->high+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) /\ exists before packet tailfin x,reached(Yh guestFn_process_unchecked_system_transaction)sys YeJ before/\ Ya before(strlit "out")packet/\w2n msg+176<=w2n packet/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ Qbq.driver_prefix head x/\Yan Yar x=true/\lower<clock x/\ live_history Live head x/\Live x/\Extra x/\(Ycb x tailfin bs tx msg fence first/\account_snapshot x tailfin bs tx/\YLa x tailfin tx/\Yb7 tailfin tx) /\ (forall(stop:word 64)(owns:word 64->N->Prop),w2n packet+96<=w2n stop ->Y7 x bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->Ykn before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yaz before w q ->Yl7 bs arr tx packet q/\Yiv bs buf q) /\ (forall v prev w q,Yaz sys v prev ->Yaz before w q ->Yo5 tx prev q) /\ YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop/\ Yom tailfin before tx packet/\ YibM x tailfin before bs pl rows n bo arr tx log buf msg fence first/\ (forall dir,Y6y bs arr tx msg fence first dir x ->YlB x dir ->YSQ x dir tx(dimword 64) ->YlB before dir/\Yok before dir tx/\ (forall area,YdG x dir area ->YdG before dir area))).
Proof.
intros D start lower Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr BandOrder Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean Prefix.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))as Path.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yicr input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Front:w2n YG<=w2n bs).
{ pose proof Prior as((BG&_) & (old0&h0&key0&j0&owner0&tab0&_&_&_&_&_&_&_&_&_&B0&_&Sp&_) &_).
rewrite BG in B0;injection B0 as<-;exact Sp. }
set(floor:=w2n tx).
assert(Bound:w2n(YD bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&directory&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbX bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr Arr)))). }
destruct(Yid4 input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean)as(Packets&Buff&Writers&_&Steps).
pose proof(proj2(YiYz start head lower bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Writers))as Move.
assert(Storage:forall a,YdU Live head a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&Time&Same&Hist).
pose proof(YYO input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site Before After Entry Packets Steps x Hist On Time)as Chains.
destruct(proj1(proj2(Heads x Hist On Time)))as(((ev&rec&tail&root&stack&Exec&_&Spill&_) &_) &_).
pose proof(proj1 Exec)as(E&Cur&_).
exists(cons(ev,rec)tail).
exact(Ygs bs pl rows n bo arr tx log buf msg fence first x a _ Same(Chains ev rec tail(conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history Live head last ->lower<clock last ->Y7Z head(clock last-1)).
{ refine(YiZ1 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D M Site U P Front Before After Fuel Buff Writers _).
intros x Pr On Time Hist.
destruct(Packets x Hist On ltac:(lia))as(Full&Stack&Own&Order).
pose proof(YYO input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site Before After Entry Packets Steps x Hist On ltac:(lia))as Chains.
exact(conj Full(conj Stack(conj Own(conj Order Chains)))). }
assert(Every:forall x,live_history Live head x ->Yan Yar x=true ->high+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x).
{ intros x H O T;exact(YYO input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site Before After Entry Packets Steps x H O T). }
split;[exact Every|].
specialize(Prefix Every Storage).
assert(Stored:forall a,YdU Live head a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&Time&Eq&Hist);apply Storage;exists x.
split;[exact Pr|split;[exact On|split;[unfold lower in*;lia|exact(conj Eq Hist)]]]. }
specialize(Prefix(fun sel=>YiZ4 head lower bs pl rows n bo arr tx log buf msg fence first Live sel(path_mapped _ _ _ _ M Site)Stored Moves)Moves).
assert(Ready:forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->live_history Live head x/\Yaw x).
{ intros x P0 On Lt;destruct(Prefix x P0 On Lt)as(H&L&_);exact(conj H(proj2(proj2(Tables x L)))). }
destruct(YjMK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first Live D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr BandOrder Packets Steps Ready)as(b&packet&tailfin&x&B&O&Fit&Child&Pr&On&Lt&H&Pass&Publish).
exists b,packet,tailfin,x.
refine(conj B(conj O(conj Fit(conj Child(conj Pr(conj On(conj Lt(conj H(conj(proj1(proj2(Prefix x Pr On Lt)))(conj(proj2(proj2(Prefix x Pr On Lt)))(conj Pass _))))))))))).
intros stop finalRegions Size RT Region;exact(Publish stop finalRegions Size RT Region(Move(fun u Pre Enabled Time=>proj1(Prefix u Pre Enabled Time)))).
Qed.
End QctD.
Module QctE.
Import QT2 QoJ QceX QceY Q7m Qnt Qjw Qrr QoV QaV Qq8 QoQ Qcy QlL Q77 QdJ QtQ Qfg QcA QOc Q58 QcfM QcfL QcfK QcfB QcfC Qc0 Qu8 QpH QcXm QcfP Qoo QcfO QcfJ Qsm QaS QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QcfQ QBA QBv QG4 QCL Qvu QeD QqU Qnq.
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
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qb3 QeP Qcb Qas Qb0 QT QU Qdv Qcc QjT Qan Qa4 QaG Qah Qbq QaR QQ QaH Qb6 Qac Qai Qb5 Qd7 QJ Qer QeJ Qou Q0Q QcYc Qlr Qha QiW QcO Qja QjB Qjx QcB QbS Qcd Qfv Qb1 QY QaQ QN Qgu QG Qa3 Qay QbV Qco Q5U Qya Q0B Qpi Qok QbU Qd3 QmB QaK Qf1.
Import QVN FrameIterationWork.
Import QcfT Qu4 Qccn Qcck Qccl Qccm Qel Qau QkO QZf QnO Qd6 Qccp QcfU QlH QYg QcWd QMD QcfZ Q7m QfY Qcdf QcWu Qat Qcu Qcdh Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Qct Qae Q73.
Open Scope N_scope.
Import QnI Qms QcY0 QlL QcYW.
Local Opaque evaluate Yi guestAst.
Import QoI QnY QhP Qig Qcg1 QcZC Qsg QcD.
Import Qkx Qlr QaQ Qab Qae QQ.
Import QciW QciX Qcig Qcij QtQ QnI Qcik QT2 Qcoi QctD QceT.
Theorem YjMM input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns ws dir reservation(stop:word 64)before(floor:N):let bytes:=w2n stop-w2n reservation in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in let Live:=fun x=> (YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycr x in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start high ->YA QG.entry_call start high ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbT sys bo arr pl rows n bs cell ->YdS start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->FLOOKUP(globals sys)Ybv=Some(ValWord buf) ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->Ykr launch child ->Yc8 launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->YbR start high ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) -> (forall x,reached driver head Yb8 x ->YbF x log) ->YjB head msg owns -> (Yoe(Yc9 head) ->Ypv head bs msg(Yc9 head)) -> (forall ev,YF head ev ->Ybh head ev msg) -> (forall ev,YF head ev ->Ybn head ev 16=0) ->Live head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->YnF owns head ->YiB sys(Yc2(Yic sys)) -> (forall key,FLOOKUP(globals sys)Ybv=Some(ValWord key) ->forall w q,Yaz sys w q ->Yiv bs key q) -> (forall q,target_clear sys bs tx arr q ->forall b len,YV q b len ->owns b len) -> (forall wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) ->let WideLive:=fun x=> (YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide reservation bytes/\Yaw x) /\Ycr x in WideLive head ->Yfw dir(w2n arr+128) (w2n tx)wide head ->YLy bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes wide start head high) ->w2n(YD bs)+64<=w2n log ->reached(Yh guestFn_process_unchecked_system_transaction)sys YeJ before ->Ya before(strlit "out")reservation ->w2n reservation+96<=w2n stop ->exists tailfin x,evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ Qbq.driver_prefix head x/\Yan Yar x=true/\lower<clock x/\ live_history Live head x/\YlB x dir/\ Y6y bs arr tx msg fence first dir x/\(Ycb x tailfin bs tx msg fence first/\account_snapshot head tailfin bs tx/\(YLa x tailfin tx/\Yb7 tailfin tx) /\Live x/\ YwT sys head x bs tx arr) /\ Ykn before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yaz before w q ->Yl7 bs arr tx reservation q/\Yiv bs buf q) /\ (forall v prev w q,Yaz sys v prev ->Yaz before w q ->Yo5 tx prev q) /\ w2n msg+176<=w2n reservation/\ YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop/\ Yom tailfin before tx reservation/\ YpN(w2n reservation+96)tailfin before bs pl rows n bo arr tx log buf msg fence first/\ YbG before msg/\ Ym6 before bs pl rows n bo arr tx log buf ws dir floor reservation bytes/\ YlB before dir/\Yok before dir tx/\ (forall area,YiB sys(Yc2 area) ->YdG x dir area) /\ (forall area,YiB sys(Yc2 area) ->YdG before dir area).
Proof.
intros bytes D start lower Live Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds Digit Nib Sponge Low Sub Journal Query Initial Links Empty Init Own Room Target AreaEntry BufOrder PriorOwn Supply KeyGap Seen Output Size.
destruct(Ycm _ _ _ U0 P0)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))as Path.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YioC input ctxt s0 k lower out sys fin ret bs pl rows n bo arr cell launch launched child head tx log(BuilderKeyBuffer buf)msg fence first D U P Out To Sys Cut Run Prior Cell Cache Lo(N.le_trans _ _ _ Sponge Low) (reached_trans _ _ _ _ _ _ Tail At)Active Quiet Group Call Head)as(SeedMeter&Root&Place&Fields).
destruct(Yicr input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Bound:w2n(YD bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&priorDir&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbX bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr CatalogFloor)))). }
pose proof(path_mapped _ _ _ _ M Site)as Mhead.
assert(PL:w2n pl<=w2n arr+128)by(lia).
assert(Floor:w2n pl<=floor)by lia.
assert(Origin:YgO start driver head).
{ exists out;exact(conj Out(reached_trans _ _ _ _ _ _ To Path)). }
assert(HeadBound:forall bound,YiB sys(Yc2 bound) ->YdG head dir bound).
{ intros bound SeedBound.
pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
exact(Yirs head dir bound tx(proj1(Yio0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir bound SeedBound D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head ltac:(intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi)Account))). }
assert(InitialReads:YdG head dir(Yc2(Yic sys)tx) /\(forall m,Ya after(strlit "msg")m ->YbG head m)).
{ pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
refine(Yio0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir(Yic sys)AreaEntry D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _ Account).
intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct InitialReads as(Area&OrderHead).
pose proof(Yic2 head dir tx _ Area)as Seed.
destruct(Yick input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)as((tf0&final0&result0&Child0&Drive0&End0) &_& (originWorld&originItem&PriorCache&HeadCache) &_).
assert(BufGap:forall hp w q,Yn sys hp ->Yb0 sys hp w q ->Yiv bs buf q).
{ intros hp w q Ptr C;apply(BufOrder buf BufKey w q).
destruct PriorCache as(h0&Pq0&Al0&Cap0&Base0& (K0&_)).
unfold Yn in Ptr,Pq0;rewrite Ptr in Pq0;injection Pq0 as<-.
rewrite(proj1 C)in K0;injection K0 as<-.
exact(ex_intro _ hp(conj Ptr(conj Al0(conj Cap0(conj Base0 C))))). }
pose proof(Yhbl sys head dir tx originWorld originItem Area PriorCache HeadCache)as ZoneHead.
pose proof(OrderHead msg Msg)as Warm.
rename owns into base,Live into BaseLive,Init into BaseInit,Target into BaseTarget,Query into BaseQuery,Sub into BaseSub,Own into BaseOwn.
destruct(YiNp head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes base(proj1(proj1 BaseInit))Seed Warm CatalogFloor)as(hp&parts&records&zones&index&Hptr&Max&Frozen&G&Span).
set(owns:=fun b len=>base b len \/ (Qel.YeK head hp dir parts records zones b len \/Qau.YV index b len)).
set(Live:=fun x:state 64 HostMemory.HostMemory=> (YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycr x).
assert(Init:Live head)by exact(conj(conj(conj G(proj2(proj1(proj1 BaseInit))))(proj2(proj1 BaseInit)))(proj2 BaseInit)).
assert(Cover:Yfw dir(w2n arr+128) (w2n tx)owns head).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(Span b len Q)). }
pose proof(Supply owns(fun b len R=>or_introl R)Init Cover)as SupplyAt.
set(sel:=Yib5 head(w2n tx)owns).
pose proof(Yhbj sys head dir tx parts records zones index originWorld originItem Area Frozen PriorCache HeadCache)as CacheLayout.
pose proof(Yib7 head dir(w2n arr+128) (w2n tx)owns Cover CacheLayout)as Selected.
pose proof(Yib6 head(w2n tx)owns)as ClearHead.
assert(Incl:forall p len,sel p len ->owns p len)by(intros p len S;exact(proj1 S)).
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len S;pose proof G as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B p len(Incl p len S))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 S)))). }
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len R;left;exact(BaseSub x len R)).
assert(Own:owns reservation bytes)by(now left).
assert(Extend:forall q,Yca 20 base q ->Yca 20 owns q).
{ intros q(Fit&Read);split;[exact Fit|intros c X].
destruct(Read c X)as(b&len&R&C);exists b,len;exact(conj(or_introl R)C). }
assert(Query:YjB head msg owns)by(intros q Eq;exact(Extend q(BaseQuery q Eq))).
assert(Target:YnF owns head).
{ intros ev Act;destruct(BaseTarget ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(SubR:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len).
{ intros b len[B|[-> ->]];[exact(Sub b len B)|exact Own]. }
assert(Balance:YAV bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YQV input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high YrE).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YZS input ctxt s0 k high Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YrE u v/\Yaw v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:YgO start Qcu.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
exact(proj2(YII input ctxt s0 k high Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(YieQ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head high Mhead Own Room Bound Geo Setters)as Pending.
  assert(ReadParts:forall cut,high<=cut ->YkO head cut Live -> (forall x,live_history Live head x ->Yan Yar x=true ->cut+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yar x=true ->cut+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdU Live head a cut ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf5 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdU Live head a(cut+1) ->Yf5 sel a) -> (forall a,reached driver head Ybo a ->YbF a log ->YGf a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo) /\ Y22 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head cut/\ covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\ history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YB QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YA QG.entry_call start cut)by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycm _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:YbR start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut YrE).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YrE u v/\Yaw v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybo a ->YbF a log ->YGf a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo).
{ intros a Here Names.
refine(YII input ctxt s0 k cut Ybo a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _))))))) (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcu.finish_body en ->YbF en log ->forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YC b len p ->YZR Qcu.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M(Qaw.Yac _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank(Yi0h bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:Yfw dir(w2n arr+128) (w2n tx)owns a).
{ exact(YQo a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(YiZR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind _).
exact(YilC bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm(YiZg bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords(fun en z result child0 rec parent prev EntryE=>YilJ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev OriginA LiveA Heads Every Epi Kind EntryE) (creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Incl Site Bound Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
refine(conj PublishSites(conj _(conj LocalFinish Reads))).
refine(YisR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(Qaw.Yac _ _ _ D)ltac:(lia)ltac:(lia)ltac:(lia)_ Mhead Room Bound SubR Geo Stored LocalFinish BodyWords _).
- intros en Here Names p Cell0.
pose proof(proj1(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_&Tx0&Fm0&Mf0&_).
refine(history_update_accounts input ctxt s0 k cut Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room fence(w2n first-w2n fence)p(Sub _ _(or_intror(conj eq_refl eq_refl)))ltac:(unfold YC in*;lia)ltac:(lia)).
+split;reflexivity.
+destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)).
- intros x Past OnX TimeX.
exact(YCt Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)x Past OnX ltac:(lia)). }
destruct(YieO bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k sys head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry SeedMeter Sys Path ltac:(rewrite Run;unfold lower in Cut;cbn[snd];lia)Log Pending(fun cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T=>let Read:=YCt Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead(proj2(proj2(proj2(ReadParts cut Le Fuel0 Heads0 Every Stored(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(Ymu _ _ _ _ O)))))))x Hist On ltac:(lia)in conj(YQo x dir(w2n arr+128) (w2n tx)sel owns Incl Read) (ex_intro _ sel(conj Read(conj(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YVy _ _ _ Hist) (conj On(conj T(conj eq_refl Hist))))))Incl))))SupplyAt)as(Fuel&Dispatch).
pose proof(YiZj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ymu _ _ _ _ O)))as Step.
destruct(YiZh bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ymu _ _ _ _ O)))as(Regions&Heads).
assert(Sites:(forall x,live_history Live head x ->Yan Yar x=true ->high+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdU Live head a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf5 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdU Live head a lower ->Yf5 sel a) -> (forall x,live_history Live head x ->Yan Yar x=true ->lower<clock x ->YwT sys head x bs tx arr) /\ YiZ7 Live head dir(w2n tx)high(w2n arr+128)sel/\ (forall x,live_history Live head x ->Yan Yar x=true ->lower<clock x ->Yfw dir(w2n arr+128) (w2n tx)sel x) /\ Y22 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ Y2d bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros Every Stored ClearCache.
destruct(ReadParts high(N.le_refl _)Fuel Heads Every Stored ClearCache)as(PublishSites&WarmArm&LocalFinish&Reads).
split.
{ intros x Past Enabled Time q Clear c len Seg LowC addr Inside.
destruct(proj1 Clear c len Seg)as(_&_&EndC).
refine(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads Selected x Past Enabled ltac:(unfold lower in Time;lia)c len _ LowC EndC addr Inside).
split;[left;exact(PriorOwn q Clear c len Seg)|split;[exact EndC|]].
intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri)b size Piece.
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
assert(item=originItem).
{ refine(Ya9 head ht tx item originItem(YaQ _ _ _ Ri) (YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
subst item.
destruct(proj1(proj2(proj2 Clear)))as(w&prev&LivePrev&Apart).
destruct(live_cache_unique sys originWorld originItem w prev PriorCache LivePrev)as(-> & ->).
destruct(Apart b size c len Piece Seg)as[Prev|Next];[right|left];assumption. }
split;[exact(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)|].
split.
{ intros x H O T;exact(YCt Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x H O ltac:(unfold lower in*;lia)). }
split;[exact WarmArm|].
assert(Inputs:YiXV bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(conj Fuel(conj Step(conj _ Dispatch))).
intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
assert(TimeB:high+1<=clock b).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Path Hit))as T.
rewrite Run,E in T;cbn[snd]in T;unfold lower in Cut;lia. }
refine(proj2(LocalFinish a b Hit Done E ltac:(lia)OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(YoC _ _ _ _ pre a Same(YCt Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Hist On ltac:(lia))). }
assert(Residual:YiMx bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(YiXW bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance _ Inputs).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
assert(Finish:Q0B.Yil8 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high).
{ intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(YwU pre a dir _ Frame(Y7B _ _ _ _ _(YCt Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Past On ltac:(lia)))). }
refine(Yil9 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high Mhead Own Room SubR Geo Stored Finish PublishSites _).
refine(YiMy input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head head D U0 P0 Digit Nib Sponge Low Floor PL Origin Site _ Room SubR Bound Geo Empty Target _).
- constructor.
- exact Residual. }
destruct(Seeds high(N.le_refl _))as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Meter:YkO head lower Live).
{ intros x Past On Time;exact(Fuel x Past On ltac:(lia)). }
assert(Tables:forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x).
{ intros x((R&Link) &_).
exact(conj(proj1 R)(conj(Yex x bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
set(Extra:=fun x:state 64 HostMemory.HostMemory=>Y22 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ Y2d bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ (forall a,YdU Live head a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) /\YwT sys head x bs tx arr/\YSQ x dir tx(dimword 64) /\YlB x dir/\Y6y bs arr tx msg fence first dir x/\ (forall bound,YiB sys(Yc2 bound) ->YdG x dir bound)).
assert(Ready:(forall x,live_history Live head x ->Yan Yar x=true ->high+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdU Live head a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf5 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdU Live head a lower ->Yf5 sel a) -> (forall last,live_history Live head last ->lower<clock last ->Y7Z head(clock last-1)) ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->live_history Live head x/\Live x/\Extra x).
{ intros Every Storage ClearCache Moves x Past On Time.
destruct(Sites Every Storage ClearCache)as(Protect&ReadSteps&ReachReads&WarmArm&Checks).
destruct(Yil7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init Checks x Past On ltac:(unfold lower in*;lia))as(Hist&Lx).
refine(conj Hist(conj Lx(conj WarmArm(conj Checks(conj Storage(conj(Protect x Hist On Time)_)))))).
assert(Away:Yf5 sel x).
{ apply(ClearCache sel ClearHead Sizes);exists x;refine(conj Past(conj On(conj _(conj eq_refl Hist))));lia. }
destruct(ReachReads x Hist On Time)as(h&ps&rs&zs&ix&Ptr&Fr&Cov).
pose proof Fr as(h0&Di&Lim&Name&Rdy).
pose proof(proj1 Di)as DirPtr;unfold Yn in DirPtr;rewrite Ptr in DirPtr;injection DirPtr as<-.
pose proof(proj1(Tables x Lx))as Rt.
split;[exact(YibB Live head dir tx high(w2n arr+128)sel Mhead Selected(YibA head dir _ tx Area)ReadSteps x Hist On Time)|].
split.
- split.
2:{ refine(YiZB Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected ZoneHead ReadSteps _ Moves x Hist On Time).
intros a Ha Oa Ta.
assert(Orig:YdU Live head a high)by(exists a;exact(conj(YVy Live head a Ha)(conj Oa(conj(N.lt_le_incl _ _ Ta)(conj eq_refl Ha))))).
destruct(Storage a Orig)as(frames& (w&q&_&_&C&_) &_).
exists w,q;exact C. }
exists h,ps,rs,zs,ix;refine(conj Di(conj Name(conj Rdy _))).
intros w q Q p len J;exact(Away w q Q p len(proj1(Cov p len J))).
- split.
2:{ intros bound SeedBound;exact(Yirt Live head dir bound(w2n tx)high(w2n arr+128)sel Mhead Selected ReadSteps(HeadBound bound SeedBound)x Hist On ltac:(unfold lower in*;lia)). }
exists h,ps,rs,zs,ix;refine(conj Ptr(conj _(conj Fr(conj _ _)))).
+destruct Rt as(h1&_&_&_&H1&_&Cap&_).
unfold Yn in H1;rewrite Ptr in H1;injection H1 as<-;exact Cap.
+refine(Yex x bs tx msg fence first _ owns Rt _).
intros p len J;exact(Incl p len(proj1(Cov p len J))).
+intros p len J;exact(proj2(Cov p len J)). }
destruct(YjML input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns Live Extra D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr ltac:(assert(Min:88<=w2n YG)by(change(w2n YG)with 2701132496;lia);lia)Meter Query Journal Tables Heads Light LaunchReady Regions Layout Clean Ready)as(Every&b&pkt&tf&x&B&O&Fit&Child&Pr&On&Lt&H&Lx& (WarmArm&PaidSites&StorageExit&PriorLoop&Zone&ReadGap&ReservedReads&AtBound) &Pass&Publish).
assert(b=before)by exact(YDX sys b before(proj1(path_mapped _ _ _ _ M Sys))B Seen).
subst b;unfold Ya in O,Output;rewrite Output in O;injection O as<-.
assert(Forget:forall y,Live y ->BaseLive y).
{ intros y(((TablesY&Reg) &LinkY) &St).
exact(conj(conj(conj(Yex y bs tx msg fence first base owns TablesY(fun _ _ R=>or_introl R))Reg)LinkY)St). }
assert(BasePast:live_history BaseLive head x).
{ clear - H Forget;induction H as[|a b P IH Past O Run A B];[constructor|].
exact(history_next BaseLive head a b IH Past O Run(Forget a A)(fun T=>Forget b(B T))). }
pose proof(YiXR input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(Yint bs pl rows n bo arr tx log buf msg fence first head lower Live start Mhead Actions Heads Every)as NonLog.
pose proof(Yinn bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M U P Site After(N.le_trans _ _ _ Sponge Low)Before Query Meter ltac:(unfold lower;lia)Light LaunchReady(proj1 Mhead)ltac:(destruct G as(h&os&fs&hot&Ptr&_&Hi&_);exists h;exact(conj Ptr(conj(N.le_0_l _)Hi))) (fun z L=>proj1(proj2(Tables z L)))Heads Every NonLog)as Mutating.
pose proof(Yinl bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Sponge Low)Sub Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in*;lia))Mutating)as MemoryRows.
pose proof(Yinj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M Site Digit Low Lo KeyGap ltac:(lia)Sub MemoryRows)as Readers.
pose proof(YinB bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head lower Mhead Readers)as Steps.
pose proof(YelE Live head bs tx lower Steps x H On Lt)as LoopRows.
pose proof(Ycg head x tf bs tx LoopRows(proj1(proj2 Pass)))as ToEnd.
exists tf,x.
refine(conj Child(conj Pr(conj On(conj Lt(conj BasePast(conj ReadGap(conj ReservedReads(conj(conj(proj1 Pass) (conj ToEnd(conj(proj2(proj2 Pass))(conj(Forget x Lx)PriorLoop))))_)))))))).
destruct(Publish stop owns Size(proj1(Tables x Lx))Own)as(Owner&Bands&Earlier&SourcePub&PacketFrame&Iterator&Transfer).
rewrite Child in Child0;injection Child0 as<-.
pose proof(YaP _ _ _ _ Path)as Time0;rewrite Run,Drive0 in Time0;cbn[snd]in Time0.
pose proof(Yi0r bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head final0 result0 high Mhead Own Room Init PaidSites Drive0 ltac:(unfold lower in*;lia))as(FinalReg&_).
pose proof(YisS final0 tf before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns(YI _ _ _ _ Drive0 Mhead)End0 Room Size Own FinalReg SourcePub)as PacketBefore.
assert(FinalWarm:YbG before msg).
{ assert(Continue:Yirw head msg high).
{ refine(Yis1 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init PaidSites Geo StorageExit _ _).
- intros a0 b0 Hit Done E0 TimeWarmChild Past0.
exact(WarmArm a0 b0 Hit Done E0 ltac:(unfold lower in TimeWarmChild;lia) (Ymu _ _ _(high+1)Past0)).
- refine(YisM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D U P Site Bound Geo Sub(fun z Past OnZ TimeZ=>Heads z Past OnZ ltac:(unfold lower in TimeZ;lia)) (fun z OriginZ=>StorageExit z(Ymu _ _ _ high OriginZ)) (N.le_trans _ _ _ Sponge Low)Query Empty(proj1 M)Meter(fun z Past OnZ TimeZ=>Every z Past OnZ ltac:(unfold lower in TimeZ;lia)) (fun j Tj=>Seeds j ltac:(unfold lower in Tj;lia))M Digit Sponge PL). }
refine(Yirz final0 tf before bs pl rows n bo arr tx log buf msg fence first reservation stop SourcePub End0 Room Size _).
refine(Yiry head final0 result0 high bs pl rows n bo arr tx log buf msg fence first floor Live Mhead Geo Drive0 ltac:(unfold lower in*;lia)Continue Warm _ StorageExit).
intros x0 Pr0 On0 Clock0.
destruct(Yil7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init PaidSites x0 Pr0 On0 Clock0)as(Past0&L0).
exact(conj Past0(proj2(proj1 L0))). }
destruct(Transfer dir ReservedReads ReadGap Zone)as(BL&SL&MoveBound).
assert(AtBuilder:forall area,YiB sys(Yc2 area) ->YdG before dir area)by(exact(fun area S=>MoveBound area(AtBound area S))).
refine(conj Owner(conj Bands(conj Earlier(conj Fit(conj SourcePub(conj PacketFrame(conj _(conj FinalWarm(conj PacketBefore(conj BL(conj SL(conj AtBound AtBuilder)))))))))))).
assert(TxLo:w2n tx<=w2n reservation+96).
{ pose proof G as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
assert(BaseAddr:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge Low)).
assert(Alloc:YaK(w2n reservation+96)(globals head)).
{ destruct G as(h&os&fs&hot&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(proj2(proj2(Fits reservation bytes Own)))as Room0.
exists h;split;[exact Ptr|split;[unfold bytes in Room0;lia|exact Hi]]. }
exact(Yinu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x reservation Live D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell BaseAddr Before H On Lt(fun _ L=>proj2 L) (fun addr Seed0=>YinK bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live input ctxt s0 k D M Site Digit Low Before After(YinM bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia)) (fun _ z=>z) (YinP bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (YinS bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After M Query(fun z L=>conj(proj1(Tables z L))(proj2(proj2(Tables z L)))) (fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (YinW bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter M(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (YinZ bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query(fun z L=>proj1(Tables z L)) (fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yine bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After(proj1 Mhead)Alloc Query Light(fun z L=>proj1(proj2(Tables z L))) (fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z) (Yinh bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query Light(fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z) (Yinr bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site TxLo Query LaunchReady Tables Heads Every(fun _ z=>z) (Yins bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live start Mhead TxLo Actions Heads Every))))))))))tf before Iterator).
Qed.
End QctE.
Module QctF.
Import Q6Q Q3y Qchs QOc Q9y QtQ Qay QZQ Qa8 Qfy.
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
Import QaC Qas Qfy QT QbU QKb QnO QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qat Qau Qay QAN QfQ Qae Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN.
Import QLa Qcip.
Import Qt8 Qab.
Import Q99 Q4o Q3z Qay.
Import Qciw Qcj1 Qms QBA.
Import Qcj2 Qcj5.
Import Qcj6 Qcj7 Qcj8 QcB Qcy QcA.
Import QcjA QcjE QcXo QBv Qkx.
Import QcjH QcjI QcjG QcjF QcjJ Qcj4 QtQ QTt Q77 Qcj9 Qa8 Qb3 Q5f Q0x QcjK QsN Qcpd Qcpe Qcpf.
Theorem YjMN(sys x tailfin before b last prior:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp oldDir prev oldPacket registry regions records zones oldX:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let P:=Yor last hp oldDir registry regions oldX in YbE x bs pl rows n bo arr tx log buf cell dir floor msg fence first(Yze sys bs tx arr owns)packet(w2n stop-w2n packet) ->Ycb x tailfin bs tx msg fence first ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->88<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yn sys tx ->YixL sys bs arr prev last hp oldDir prior oldPacket registry regions records zones oldX ->YixO last sys hp oldDir bs arr buf records zones oldX ->Y1c sys bs tx arr P ->YNq sys b ->YbG b msg ->Ym6 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->YitG b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(YBx P).
Proof.
intros owns P Reg Pass Pub Frame Low Key KFront Front Room Size Ptr Saved Sources Clear Origin Warm Packet.
destruct(YitM sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P Reg Pass Pub Frame Room Size ltac:(lia)ltac:(lia)Clear)as(R&Q).
refine(conj Warm(conj(conj R Packet)_)).
pose proof(Sources)as(ps&Buf&Cover&_&_&_&_&Back&_).
pose proof(Saved)as(_&_&_&Group&Accounts&_&_&_&_&Grow&_).
specialize(Grow tx Ptr).
assert(Old:forall c len,oldX c len ->88<=w2n c/\w2n c+len<=w2n tx/\YBx P c len).
{ intros c len Part.
destruct(proj1 Group)as(_&Sep&_);destruct(Sep c len Part)as(A&_&E&_).
split;[exact A|split;[lia|]].
intros d k J;destruct(Y8W oldX prior last hp registry regions oldPacket oldDir Group Accounts d k J)as(_&_&_&Away).
exact(Away c len Part). }
destruct(Old buf 64 Buf)as(BLow&BEnd&BSafe).
pose proof R as(top&_&_&_&Top&_&_&_&TF&FM&_).
exists(available P packet top).
refine(YitL b bs tx msg fence first owns P packet top buf arr hp(w2n stop-w2n packet)R Q(or_intror(conj eq_refl eq_refl))ltac:(lia)Top Low Key KFront Front Room BLow BEnd BSafe(proj1 Clear)_).
intros t ac T Ready Name c len Seg.
destruct(YBA last sys b Back Origin t ac T Ready Name)as(h0&H0&A&G).
destruct(Old c len(Cover h0 ac H0 A(or_intror G)c len Seg))as(L&E&Avoid).
destruct(Packet)as(y&parts&rs&zs&os&fs&index&Y&_&_&_&_&_&_&Nm&_&_&I&_&_&_&_&_&_&_&Away).
rewrite Nm in Name;injection Name as Eq.
assert(index=ac)by exact(Ya9 b y t index ac(YaQ b y index I) (YaQ b t ac Ready)Eq).
subst index.
destruct A as(BL&BW&Wide&Live).
destruct(YhM last h0 _ _ _ _ Live BL Wide c len Seg)as(_&W&_).
specialize(Away c len Seg);unfold Yn in T;rewrite Top in T;injection T as<-.
refine(conj L(conj W(conj _(conj _ Avoid)))).
- destruct R as(y0&_&_&_&Hp&_&_&_&_&_&M&End&_).
unfold Yn in Hp;rewrite Top in Hp;injection Hp as<-;lia.
- unfold YU in*;lia.
Qed.
End QctF.
Module QctG.
Import Qci4 Q0r QciA Qat QtQ QlP Qau QcXH QciB Qc0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QwH QfJ QcQC Qai1 Qb8 Qcb Qb2 Qas QqP QEU QT QLQ QU Qcc Qbx Qaw QLe Qan Qah QciF QHK QTX QaY QQ QdV Qun Qac Qai Qoy Qc4 QJ QjY QciA Qfn QR6 Qy0 QY QN QG QavS QjO Qaw4 QQi QQ5 Qae Qba Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation Yy3:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yl5).
Import QcHr Qg2.
Theorem later_wrapper_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv wrapper0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->YcO sys bs ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YhS wrapper0 ->Yaw wrapper0/\ exists tx,Yn sys tx/\FLOOKUP(globals wrapper0)(strlit "ts")=Some(ValWord tx) /\ account_snapshot sys wrapper0 bs tx/\(forall q,target_clear sys bs tx arr q ->Ycd(YV q)sys wrapper0).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeDv start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(Yy3,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys Yy3 mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yig _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycup input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y68 start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yff _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo1 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Ywd input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YTx true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
assert(Tsys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Ytx start sys mid lower M Base FreshSite U P Tsys Fresh)as(base&H&Ts&_&Dfresh&Bfresh&Older).
pose proof Group as(_&_&_&_&_&_&BsEnd&_&_&Ts0&_).
rewrite Ts0 in Ts;injection Ts as<-.
assert(Bound:forall hp,Yn sys hp ->w2n bs+80<=w2n hp).
{ intros hp Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;lia. }
assert(Links:Yaw mid).
{ apply(YhqU start sys mid lower M Base FreshSite U P Tsys Fresh);intros block h1 Bg Hh;rewrite Stored in Bg;injection Bg as<-.
split;[lia|exact(conj(Bound h1 Hh)SysLinks)]. }
destruct(YeF6 input ctxt s0 k b sys ext_body ent pl target lower D Beacon Pl At Origin Tsys U P Visit)as(nib0&N0&Nlow&Sponge&_).
pose proof(YirV start sys target M Base At Origin)as AlT.
destruct(YHL bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as(Ge&Ce).
pose proof(YirR input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0 D Out(reached_trans _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)AlT Lo Near Addr U P(Ycc mid ent eq_refl Links)Call PostTime)as Post.
pose proof(YirT input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0 D Out(reached_trans _ _ _ _ _ _ Site Visit)Ge Ce ltac:(lia)N0 Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)AlT Lo Near Addr U P(Ycc mid ent eq_refl Links)Call PostTime)as ReadSnap.
pose proof(YeE8 bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev D Out(reached_trans _ _ _ _ _ _ Site Visit) (conj Ge Ce)ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as Done.
destruct(YHL bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
destruct(Yd6H YHt Yl5 YhS ready last rv returning_system_constructor_path Tail)as(wrapper&final&Route&Wrap&Frames&Times).
pose proof(YdH _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Next From)as W.
assert(wrapper0=wrapper)by exact(Yed7 sys wrapper0 wrapper(proj1 Ms)Hit W);subst wrapper0.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Tables as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bg&_).
destruct(Y3v sys ready wrapper hp Ms Mr Ptr Hi Next Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6L start wrapper next M Base Full Hn)as Aln.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbJ _ _ _ _ From).
pose proof(QTX.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YIS _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(active_catalog_older_frame ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor Mr Tables Final Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H0=>Keep a H0)Keys)as(WGroup&_).
split.
2:{ exists tx;split;[exact H|split].
- destruct WGroup as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg.
- assert(Low:88<=w2n bs)by(pose proof(proj1 S)as(_&L1&L2&_);lia).
split.
2:{ intros q Clear c len x Seg Cell.
destruct(YeWH start sys mid M Base FreshSite Fresh)as(owner0&Tx0&Fields).
rewrite Ts0 in Tx0;injection Tx0 as<-.
pose proof(YiZr sys mid bs pl rows n bo arr tx(proj1(proj2(proj2 S)))H Low BsFit Dfresh Bfresh Older)as Seed.
pose proof(target_ext_code sys q input ctxt s0 k out ent post target lower ev bs pl rows n bo arr tx log buf cell directory floor nib0 D Out(reached_trans _ _ _ _ _ _ Site Visit) (YirP ent bs pl rows n bo arr tx log buf target Ge Lo Near)Ce ltac:(lia)N0 ltac:(lia)ltac:(lia)Nlow Sponge CellFit BufFit KeyEarly ltac:(lia)AlT ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear(Yd5 sys mid ent bs tx eq_refl Seed)Fields Call PostTime c len x Seg Cell)as Same.
pose proof(proj1 Clear c len Seg)as(Gap&_&End).
unfold YC in Cell.
exact(eq_trans(Keep x ltac:(lia))(eq_trans Same(Older x ltac:(lia)ltac:(lia)))). }
refine(Ycg sys mid wrapper bs tx(YiZr sys mid bs pl rows n bo arr tx(proj1(proj2(proj2 S)))H Low BsFit Dfresh Bfresh Older)_).
refine(Ycg mid ready wrapper bs tx(Yd5 mid post ready bs tx eq_refl(Ycg mid ent post bs tx(Yd5 mid mid ent bs tx eq_refl(Yjh mid bs tx))ReadSnap))_).
exact(YiZs ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Tables Ptr Low Dom Byte(fun a _=>Keep a)). }
refine(Y8v ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Tables WGroup hp next Ptr Hn ltac:(lia)Dom Byte _(Ycc post ready eq_refl Post)).
intros h0 a0 E _ F;unfold Yn in Ptr,E;rewrite Ptr in E;injection E as<-;exact(Keep a0 F).
Qed.
End QctG.
Module QctH.
Import QtQ QlP Qau QcXH Qc0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfJ QcQC Qb8 Qcb Qas QT QU Qcc QfV Qaw Qah QQ QcU QaH Qac Qai QbL QJ QqK QlL QcXw QxT QcXx Qfn QY QN QG QAw Qae Qavx Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qg2 QctG.
Theorem later_process_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv process:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->YcO sys bs ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yco process ->Yaw process/\ exists tx,Yn sys tx/\FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) /\ account_snapshot sys process bs tx/\(forall q,target_clear sys bs tx arr q ->Ycd(YV q)sys process).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
pose proof(YhZt sys bo arr pl rows n bs cell S)as SeedArea.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yibu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv YRI SeedArea D Out Site U P Cut Run S CellFit)as(call&end_&msg&owner&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
destruct(later_wrapper_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv call D Beacon Pl SysLinks Out Site U P Cut Run S CellFit CallSite)as(Links&tx0&TxBase&TxName&Snap&Carry).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(Yiby wrapper returned bs pl rows n bo arr owner log buf cell directory floor msg ptr packet(YRI owner)Mw Message Region Field Lo G(YZa call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C)R)as(en&mid&frame&hp&top&Seen&_&_&HF&Tables&Scan).
assert(en=process)by exact(YeEw sys en process(proj1(path_mapped _ _ _ _ M At)) (reached_trans _ _ _ _ _ _ E Seen)Hit).
subst en.
destruct HF as[H T A Span _ _ Dom Byte Older].
split.
2:{ pose proof G as(_&_&_&_&_&_&_&_&_&Ts&_).
rewrite TxName in Ts;injection Ts as<-.
exists tx0;split;[exact TxBase|split].
- destruct Tables as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg.
- split.
2:{ intros q Clear c len x Seg Cell.
pose proof(proj1 Clear c len Seg)as(_&_&End).
pose proof G as(h0&_&_&P0&_&_&_&Fit&_).
change(Yn wrapper h0)in P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
exact(eq_trans(Older x ltac:(destruct Cell;lia))(Carry q Clear c len x Seg Cell)). }
refine(Ycg sys call process bs tx0 Snap _).
exact(YiZs call process bs pl rows n bo arr tx0 log(BuilderKeyBuffer buf)hp G H ltac:(pose proof(proj1 S)as(_&L1&L2&_);lia)Dom Byte(fun a _=>Older a)). }
refine(Y8v wrapper process bs pl rows n bo arr owner log(BuilderKeyBuffer buf)G Tables hp top H T(proj1 Span)Dom Byte _(Ycc call wrapper eq_refl Links)).
intros h a P0 L K;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;apply Older;lia.
Qed.
End QctH.
Module QctI.
Import QtQ QlP Qau QcXH Qc0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcQC Qb8 Qcb Qas QT QU Qcc Qai QavW Qaf Qbo5 QJ QbS Qfv QY QN QG Qchz Qae QXB Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qg2 Qci0 QctG QctH.
Theorem later_after_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv after:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->YcO sys bs ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->Yaw after/\ (forall tx,Yn sys tx ->FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\account_snapshot sys after bs tx/\(forall q,target_clear sys bs tx arr q ->Ycd(YV q)sys after)).
Proof.
intros D start Beacon Pl SysLinks Out Site U P Cut Run S CellFit Hit.
pose proof(YirD input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
destruct ProcessData as(process&mid&opened0&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Tmid&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
destruct(later_process_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv process D Beacon Pl SysLinks Out Site U P Cut Run S CellFit Body)as(Links&tx0&TxBase&TxName&Snap&Carry).
destruct(Ycm _ _ _ U P)as(Un&Pn).
destruct(YeEK input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D Un Pn(reached_trans _ _ _ _ _ _ Root Body)Name Empty G Process Tmid)as(other&z&Tail&_&_&_&_&_&_&_&_&Group&hp&Frame&_).
assert(other=after).
{ apply(YPa sys other after(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Body Tail)(Yrl other)).
- exact(reached_trans _ _ _ _ _ _ Hit(Yrl after)). }
subst other.
destruct Frame as[H T A Span _ _ Dom Byte Older].
split.
2:{ intros tr Htr;unfold Yn in Htr,TxBase;rewrite TxBase in Htr;injection Htr as<-.
pose proof G as(_&_&_&_&_&_&_&_&_&Ts&_).
rewrite TxName in Ts;injection Ts as Eq;subst tx0.
split;[destruct Group as(_&_&_&_&_&_&_&_&_&Tg&_);exact Tg|].
split.
2:{ intros q Clear c len x Seg Cell.
pose proof(proj1 Clear c len Seg)as(_&_&End).
pose proof G as(h0&_&_&P0&_&_&_&Fit&_).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
exact(eq_trans(Older x ltac:(destruct Cell;lia))(Carry q Clear c len x Seg Cell)). }
refine(Ycg sys process after bs tx Snap _).
exact(YiZs process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp G H ltac:(pose proof(proj1 S)as(_&L1&L2&_);lia)Dom Byte(fun a _=>Older a)). }
refine(Y8v process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)G Group hp hp H T(proj1 Span)Dom Byte _ Links).
intros h a P0 L K;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;apply Older;lia.
Qed.
End QctI.
Module QctJ.
Import QciD QtQ QlP Qc0 Qau Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QfJ QcQE Qb8 Qcb Qas QZ QT QU Qcc Qaw QbU Qaa Qow Qah QciF QTX QET QQ QaH QA0 Qac Qai QhA QavX Qaf Qbo5 QJ QaV QawR Qab Qaj Qci0 QciK Qfv QY QN QkG QG Qaw4 QavY Qchz Qba QXB Qco.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qg2 QciL QctG QctH QctI.
Theorem later_ready_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv entry ready:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->YcO sys bs ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA entry ->reached YaA entry prepared ready ->Yaw ready/\(forall owner,Yn sys owner ->account_snapshot sys ready bs owner/\(forall q,target_clear sys bs owner arr q ->Ycd(YV q)sys ready)).
Proof.
intros D start Beacon Local SysLinks Out Site U P Cut Run S CellFit Hit Rdy.
destruct(later_after_links input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv entry D Beacon Local SysLinks Out Site U P Cut Run S CellFit Hit)as(Live&StartRows).
pose proof(YirD input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros x len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Yco process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args cal ls sh C0 S0 A E B Arenas;exact(U p x f args cal ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEM input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yl after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(YJ _ _(proj1 M)_ _ Root)as Code.
assert(after=entry).
{ apply(YPa sys after entry Code).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Body TailAt)(Yrl after)).
- exact(reached_trans _ _ _ _ _ _ Hit(Yrl entry)). }
subst entry.
pose proof(reached_trans _ _ _ _ _ _ Hit Rdy)as Scope.
assert(Success:evaluate(preparation,after)=(None,ready)).
{ apply(YeFf sys after ready Code); [exact(reached_trans _ _ _ _ _ _ Hit(Yrl after))|exact Scope]. }
assert(Keep:forall finish,YC0 false after finish tailfin(ValWord child) ->memaddrs finish=memaddrs after ->be finish=be after ->Yaw finish -> (forall owner,Yn sys owner ->target_step sys after finish bs owner arr) ->Yaw ready/\(forall owner,Yn sys owner ->account_snapshot sys ready bs owner/\(forall q,target_clear sys bs owner arr q ->Ycd(YV q)sys ready))).
{ intros finish(z&Z&Eq&_)Dom Byte Links Rows.
assert(z=ready)by exact(YdZd sys z ready Code(reached_trans _ _ _ _ _ _ Hit Z)Scope);subst z.
split.
2:{ intros owner Ptr.
split.
2:{ intros q Clear pbase len x Seg Inside.
rewrite(f_equal fst Eq:memory ready=memory finish).
destruct(StartRows owner Ptr)as(_&Seed&BeforeTargets).
exact(eq_trans(proj2(Rows owner Ptr)Seed q Clear pbase len x Seg Inside)(BeforeTargets q Clear pbase len x Seg Inside)). }
exact(Ycg sys after ready bs owner(proj1(proj2(StartRows owner Ptr))) (Ycg after finish ready bs owner(proj1(Rows owner Ptr)) (unchanged_account_snapshot finish ready bs owner(f_equal fst Eq) (eq_trans(YbJ _ _ _ _ Rdy)(eq_sym Dom)) (eq_trans(QTX.reached_byte_order _ _ _ _ Rdy)(eq_sym Byte))))). }
exact(YIp finish ready Eq(eq_trans(YbJ _ _ _ _ Rdy)(eq_sym Dom)) (eq_trans(QTX.reached_byte_order _ _ _ _ Rdy)(eq_sym Byte))Links). }
destruct(YeEN after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ exact(Keep after Skip eq_refl eq_refl Live(fun owner _=>conj(Yjh after bs owner)(fun _ _ _ _ _ _ _ _=>eq_refl))). }
destruct raised;[pose proof(RaisedReturn eq_refl);congruence|].
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaP _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaP _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->YgG dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaP _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yu0 start after depth dispatch lower child _ M(Yac _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(YtQ child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
assert(Data:Yx dispatch=Yx after).
{ change(Yx(Yj dispatch)=Yx after);rewrite DispatchFrame;exact DepthData. }
pose proof(YbJ _ _ _ _ Dispatch)as Dom.
pose proof(QTX.reached_byte_order _ _ _ _ Dispatch)as Byte.
destruct(evaluate_invariants _ _ _ _ Eval)as(DomEnd&_&ByteEnd&_).
enough(DispatchResult:Yaw ended/\target_step sys dispatch ended bs tx arr).
{ apply(Keep finish Journal).
- change(memaddrs(Yj finish)=memaddrs after);rewrite End;exact(eq_trans DomEnd Dom).
- change(be(Yj finish)=be after);rewrite End;exact(eq_trans ByteEnd Byte).
- exact(Ycc ended finish End(proj1 DispatchResult)).
- intros owner Ptr.
pose proof(proj1(StartRows owner Ptr))as TsAfter.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in TsAfter;injection TsAfter as<-.
refine(target_step_frame sys after ended finish bs tx arr End(target_step_trans sys after dispatch ended bs tx arr _(proj2 DispatchResult))).
split;[exact(unchanged_account_snapshot after dispatch bs tx(f_equal fst Data)Dom Byte)|].
intros _ q _ b0 len x _ _;exact(f_equal(fun m=>m x)(f_equal fst Data:memory dispatch=memory after)). }
refine(history_dispatch_links input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out(reached_trans _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut) (proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime _(YIp after dispatch Data Dom Byte Live)).
intros ptr Read;unfold Yl in Read,TargetAtChild;rewrite(f_equal fst Data:memory dispatch=memory after),TargetAtChild in Read;injection Read as<-.
destruct(YeF6 input ctxt s0 k b sys YaM dispatch pl target lower D Beacon Local Root Target ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)U P AtDispatch)as(nib&Nib&NLo&Sp&_).
split;[exact(YirV start sys target M(Yac _ _ _ D)Root Target)|].
split;[exact Sp|intros n0 N0;rewrite Nib in N0;injection N0 as<-;exact NLo].
Qed.
End QctJ.
Module QctK.
Import Q6Q Q3y Qchs QOc Q9y QtQ Qay QbO QQQ Qaa QZQ Qa8 Qfy.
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
Import QcD Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QpH QN Qat Qau Qay QAN QfQ QFx Qae Q64 Qag QZ QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN.
Import Qcip.
Import Qt8 Qag Qab.
Import Q99 Q4o Q3z Qay.
Import Qciw Qcj1 QBA.
Import Qcj2 Qcj5 Qcik.
Import Qcj6 Qcj7 Qcj8 QcB Qcy QcA.
Import QcjA QcjE QcXo QBv.
Import QcjH QcjI QcjG QcjF QcjJ Qcj4 QtQ QTt Q77 Qcj9 Qa8 Q5f Q0x.
Import QpH QhY QqU Qhj QFx QQQ QZQ QcjL QnI QlL Qms.
Theorem YjMO(sys before b:S)p bs pl rows n bo arr tx world prev dir:code sys=Yi ->reached body sys p before ->Yj b=Yj before ->Yn sys tx ->YIA sys bs pl rows n bo arr ->Yaz sys world prev ->FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) ->YiB sys(Yc2(Yic sys)) ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)<=w2n arr+128 ->YwT sys sys before bs tx arr ->YNq sys b.
Proof.
intros C At Frame Ptr(h&log&buf&items&ix&H&_&_&_&_&_&Rows&Group&_&_&Name&_&Floor&Ready&Away&_)Cache DirName Seed Low Key Words.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Clear:target_clear sys bs tx arr ix).
{ assert(Span:forall d m,YV ix d m ->w2n arr+128<=w2n d/\24<=m/\w2n d+m<=w2n tx).
{ intros d m J;destruct(YJh sys tx ix d m(YaQ sys tx ix Ready)J)as(A&W&E);lia. }
split;[intros d m J;specialize(Span d m J);lia|].
split.
- intros c k d m(-> & ->)J;left;unfold Ydl;specialize(Span d m J);lia.
- split.
+exists world,prev;split;[exact Cache|].
intros c k d m I J.
destruct(Seed tx dir Ptr DirName)as(top&ps&rs&zs& (Top&_) &_&IndexReads&_).
unfold Yn in Top;rewrite Ptr in Top;injection Top as<-.
destruct(proj2(IndexReads ix Name Ready d m J)world prev Cache c k I);[now right|now left].
+intros u Snap hp old O Fresh r I c k d m Part J.
destruct(N.lt_ge_cases(w2n c)(w2n tx))as[Early|Late].
*destruct(Y65 sys u bs tx tx items Rows(fun v In=>proj1(proj1 Group v In))Snap hp old O Fresh r I c k Part Early)as(v&In&E).
exact(Away c k d m(or_intror(or_intror(ex_intro _ v(conj In E))))J).
*right;specialize(Span d m J);lia. }
intros top ac Top A N.
destruct system_account_index_name as(Closed&Check).
rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals b=globals before), (proj2(Yai _ _ Closed _ _ _ _ C Check At)),Name in N;injection N as Same.
assert(Word:forall i,i<=80 ->Yl b(Yq ix)i=Yl sys(Yq ix)i).
{ intros i Bound;unfold Yl.
assert(Seg:YV ix(Yq ix)88)by(left;auto).
pose proof(proj2(Ydo sys tx ix _ _ Ready Seg))as End.
rewrite(f_equal(fun z=>memory z((Yq ix+n2w i)%w))Frame:memory b((Yq ix+n2w i)%w)=memory before((Yq ix+n2w i)%w)).
apply(Words ix Clear _ _ Seg Floor).
unfold YC;rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
assert(Eq:YC5 b(Yq ix)=ix).
{ rewrite<-(Yrq sys tx ix(YaQ sys tx ix Ready))at 2.
unfold YC5,YPX;now rewrite !Word by lia. }
rewrite Same,(Yrq b top ac(YaQ b top ac A))in Eq;subst ac.
exists tx;auto.
Qed.
End QctK.
Module QctL.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import Qb8 QEG QeD QT Qag Qfw Qb2 QfU Qai Qaf QJ Qab QN QG Qk7.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qci2.
Local Example directory_checks:keeps_key(strlit "bal_accounts")YhP YaO=true/\ keeps_key Ybv YhP YaO=true/\ keeps_key(strlit "bal_accounts")YhP body=true/\ keeps_key(Yag true)YhP YaO=true/\ forallb(Qag.entry_ok(Yag true)YhP)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma Y3R input ctxt s0 k beacon sys lower p head dir buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->reached YaO beacon body sys ->reached QG.entry_call start body sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached body sys p head ->FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->FLOOKUP(globals sys)Ybv=Some(ValWord buf) ->w2n dir<=w2n buf/\ (forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord ix) ->w2n dir+176<=w2n ix/\w2n ix+88<=w2n buf).
Proof.
intros D start Beacon Hist Root Cut U P Path Name Buf.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(Ycxi input ctxt s0 k sys lower D Root Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&Site&Frame&_&_&_&_&_&_&tab&key&hp&_&_&_&_&Key&Init).
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(next&Tab&T&_&stor&_&Nxt&_&last&Stor&Len&_&High).
assert(b=beacon)by exact(Yfo start b beacon C Visit Beacon);subst b.
change(FLOOKUP(globals(Yj first))(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals(Yj first))Ybv=Some(ValWord key))in Key.
change(FLOOKUP(globals(Yj first))(Yag true)=Some(ValWord stor))in Stor.
rewrite Frame in Tab,Key,Stor.
destruct directory_checks as(A&B&S&K&Closed).
rewrite(proj2(Yai _ _(proj1 accounts_key_preserved)_ _ _ _(YJ _ _ C _ _ Root)S Path))in Name.
pose proof(YJ _ _ C _ _ Beacon)as CB.
rewrite(proj2(Yai _ _(proj1 accounts_key_preserved)_ _ _ _ CB A Hist))in Name.
rewrite(proj2(Yai _ _(proj1 builder_key_checks)_ _ _ _ CB B Hist))in Buf.
change(FLOOKUP(globals beacon)(strlit "bal_accounts")=Some(ValWord tab))in Tab.
change(FLOOKUP(globals beacon)Ybv=Some(ValWord key))in Key.
rewrite Name in Tab;injection Tab as<-;rewrite Buf in Key;injection Key as<-.
split;[lia|intros ix Ix].
rewrite(proj2(Yai _ _ Closed _ _ _ _ CB K Hist))in Ix.
change(FLOOKUP(globals beacon)(Yag true)=Some(ValWord stor))in Stor.
rewrite Ix in Stor;injection Stor as<-;lia.
Qed.
End QctL.
Module QctM.
Import QqR QqI QqG QqF Qig Q3z Q3y Qcht Qchv Q77 QlL Qms QdJ QazQ QaT Qchw QaR Q5f QaQ Qha Qd6 Qjx Qbq QtQ QlP Qau Qci0 Qci1 QcfM QcfL QcfC Qac Qc0 QBA QZ Qfy Qu8 Qc9M Q3P.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import panLang.
Import QcA QQw Q5s Qci2 Q4f QaC QcD Qb8 Qb2 QeD Qas QT QU Qdv Qcc Qaw QbU Qan Qaa Qa4 Qah QaJ QAG QAo Qcg QQ QbM QaH Qa9 QcY QVb Qai Qaf QJ Qab QeJ QciL QciU QOc QF0 QHB Qcik QDz QcO QjB Qjx QcB QbS Qfv QY QN Qat Qau QG Qa3 Qay Qt8 QfQ Qcz QcHh QbV Qae Qcnf Q0S Q9k.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qciw QLa QTt Q4o QqU.
Import Qcj4 QcjA QcjB Qc9M Qcm.
Import QcjF Qcj5 Qcj8 Qcj2 QtQ Qcik QlL Qms QBv Qae QcjM QcjL QT2 QAF Qfg Qg2 QnI QMJ QsN Qcmo Qcnd Qcne QctE Qcpd Qcpe Qcpf QctF QctJ QctK QaX Qcb Qb8 Qbx Qb68 QnO Qkq QcjJ QctL.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem YjMP input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start high ->YA QG.entry_call start high ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbT sys bo arr pl rows n bs cell ->YdS start sys bs arr ->w2n bs+80<=w2n(YD bs) ->w2n cell+8<=w2n bs ->YCK sys ->YbR start high ->YcO sys bs ->YiB sys(Yc2(Yic sys)) -> (forall key,FLOOKUP(globals sys)Ybv=Some(ValWord key) ->forall w q,Yaz sys w q ->Yiv bs key q) ->YQJ sys bs arr ->Yj9E sys bs arr.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder RegistryArchive.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yay _ _ _ _ Hist);lia).
pose proof(Yz9 input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yas out/\Ya out(strlit "pl")pl/\ reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeW _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YL0 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Yn4 input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YF9 start sys bs arr Map(Qaw.Yac _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycm _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yiro input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yirq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(later_ready_links input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ycg sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycd(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(Y1J head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YD bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym4 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yb8 x ->YbF x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YQx start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbF;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(Y3R input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
destruct(YixS _ _ _ RegistryArchive)as(wa&itemA&bufA&last&hp0&oldDir&prior&oldPacket&registry&regions&records&zones&oldX&LiveA&KeyA&Header&Saved&Sources&ClearA&Registry).
rewrite BufKey in KeyA;injection KeyA as<-.
destruct(live_cache_unique sys wa itemA v prev LiveA OldCache)as(EqV&EqI);subst wa itemA.
assert(OldIndex:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys h ix ->w2n dir<=w2n(Yq ix) /\Yav(YV ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(Yuo sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- exact(Yhao sys bs buf Header ltac:(lia)v prev OldCache hp ix Ptr Ix I b len c count Seg CacheSeg HighPiece). }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YD bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybv=Some(ValWord buf)).
{ rewrite(YSe sys before _(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(Ykt input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,YgA pl bo a ->Yfg region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(Yy2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YC p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfg;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=Yze sys bs tx arr owns).
pose proof(YXp sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(YAr head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Yca 20 owns q ->Yca 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:YnF protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbX bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjMM input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun wide IncWide LiveWide ReadWide=>YFs bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YFu bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal(YFt bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YFr bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R)) (Y3A head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yac _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yal bs tx)by(unfold Yal;lia).
pose proof(Ycg sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YirE tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop Source Room Size)as Pub.
assert(ThroughWords:YwT sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside) (eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YC in Inside.
rewrite Yo in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
pose proof(ClearA tx HP)as Clear.
assert(AtBuilder:forall b,reached Yba before Ybs b ->Yj b=Yj before ->Yin6 sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev/\ forall Q0:word 64->N->Prop,(forall p0 k0,Q0 p0 k0 ->forall c0 l0,Yor last hp0 oldDir registry regions oldX c0 l0 ->YU p0 k0 c0 l0) ->YSO sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev Q0).
{ intros b Site Frame.
refine(Yizf sys before b last prior YeJ bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev hp0 registry regions oldPacket oldX oldDir records zones Saved Clear HP ltac:(lia)ltac:(lia)ltac:(lia) (YJ _ _(proj1 Map)_ _ Root)Seen Frame Room Size ThroughWords _).
intros Keep.
assert(DirSys:exists dSys,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dSys)).
{ exists oldDir;destruct Saved as(ws1&pl1&msg1&_&_&_&_&_&DName&_);exact DName. }
destruct DirSys as(dSys&DName).
pose proof(YjMN sys x tailfin before b last prior bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0 oldDir prev oldPacket registry regions records zones oldX(proj1(proj1 LiveX))PassX Source Frame BsFloor KeyLo ltac:(lia)ltac:(lia)Room Size HP Saved Sources Clear(YjMO sys before b YeJ bs pl rows n bo arr tx v prev dSys(YJ _ _(proj1 Map)_ _ Root)Seen Frame HP(proj1(proj2(proj2 Prior)))OldCache DName AreaEntry KeyLo ltac:(lia)ThroughWords)ltac:(change(YbG(Yj b)msg);now rewrite Frame) (proj2(Ygz before b bs pl rows n bo arr tx log buf cell dir floor reservation bytes msg fence first owns Frame(conj(proj1(YitM sys x tailfin before before bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation stop(Yor last hp0 oldDir registry regions oldX) (proj1(proj1 LiveX))PassX Source eq_refl Room Size ltac:(lia)ltac:(lia)Clear))PacketBefore))))as remaining.
pose proof(YitN sys x tailfin before b YeJ Yb8 bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YBx(Yor last hp0 oldDir registry regions oldX))protected HP(YJ _ _(proj1 Map)_ _ Root)Seen(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head(Ycl head x PrefixX))))Frame ThroughWords ltac:(pose proof Sources as(partsA&_&_&_&_&_&_&_&_&_&IndexAt);destruct(IndexAt tx HP Header)as(i&N&Sz&Ri&Cl&Fl&Cov);exists i;refine(conj N(conj Sz(conj Ri(conj Cl(conj Fl _)))));pose proof Saved as(wsA&plB&msgB&Group0&Ac0&_);intros c len Piece d k0 Part;exact(proj2(proj2(proj2(Y8W oldX prior last hp0 registry regions oldPacket oldDir Group0 Ac0 d k0 Part)))c len(Cov c len Piece)))ltac:(lia)ltac:(lia)Size(proj1(proj1 LiveX))OldSegment Source(Yd5 sys before b bs tx Frame(Ycg sys tailfin before bs tx DriverRows Pub))ltac:(refine(Yih tailfin b tx TxFields _);intros spec In;pose proof(YNe spec In)as Small;change(Yl(Yj b)tx(record_offset spec)=Yl tailfin tx(record_offset spec));rewrite Frame;unfold Yl;refine(proj2(proj2 Published)tx 72 _ _ _); [left;lia|unfold YC;rewrite Yo by(pose proof(w2n_lt stop);lia);lia])AtArea ltac:(intros ix KeyI ReadyI;pose proof Sources as(ps&_&_&Pair0&Free0&Directory0&Carry0&Orig0&Back0&Named0&_);exact(Yj7m last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX ps tx ix buf Saved Directory0 Pair0 Free0 Named0 Carry0 Orig0 Back0 HP KeyI ReadyI))Limits Room remaining)as obligations.
exact(Yit1 sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YBx(Yor last hp0 oldDir registry regions oldX))registry regions(Yj7k last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX buf tx Saved Sources HP)AtArea OldSegment Source Frame ltac:(lia)Size obligations). }
pose proof(fun b Site Frame=>proj1(AtBuilder b Site Frame))as Builder.
unfold lo in L.
pose proof Registry as RegistryB.
destruct Registry as(z0&h0&previous&peers&oldOwn&oldTx&Top&Low88&More&Inners&Below&Dom0&Byte0&Slots&Kept&Each).
pose proof Top as(_&_&_&_&_&RowsZ&_&ReadyZ&_).
pose proof(YUN z0 sys bs tx h0 previous RowsZ ReadyZ Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(ReadyZ r I)))as ZSys.
pose proof(Below tx HP)as H0.
assert(Path:reached(Yh guestFn_process_unchecked_system_transaction)sys Yba before).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Yizj input ctxt s0 k sys out before mark bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first lower nib tailfin prev v z0 h0 previous peers oldOwn oldTx D Base Out To Seen Output Inc Cache KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)KB Nibble L ltac:(lia)ltac:(lia)ltac:(lia)BufEnd Align U P BoArr BufStart CatalogFloor ltac:(lia)ltac:(lia)Size Entry Bands Layout Source Limits Published Iterator OldCache Move Limit OldIndex PLName Fit BufKey ltac:(rewrite Run;exact Cut)Nib Sponge ltac:(lia)Words Top Low88 More H0(Inners tx H0)Dom0 Byte0 ZSys(Ycg sys tailfin before bs tx DriverRows Pub))as(hm&Hm&Refresh).
- intros c l a(q&Iq&Wq&Rq&Tq&Seg)Inside.
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&_).
destruct(Parts c l Seg)as(HighC&_&_).
pose proof(YOW z0 sys h0 oldOwn bs oldTx arr previous peers tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq)as ClearQ.
exact(eq_trans(ThroughWords q ClearQ c l Seg HighC a Inside)(Kept q(in_or_app _ _ _(or_intror Iq))Rq c l a Seg Inside)).
- intros c l(q&Iq&Wq&Rq&Tq&Seg).
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&Index).
destruct(Parts c l Seg)as(_&BufLow&SeedC).
split;[exact BufLow|split;[exact(BuilderBound(YiS c l)SeedC)|]].
intros hh ix Ptr0 Name0 Ready0 p l0 Piece.
destruct(Index hh ix Ptr0 Name0 Ready0 p l0 c l Piece Seg)as[Z|Z];[now right|now left].
- intros b final Site Frame Eval;split.
2:{ split.
2:{ split.
- refine(Yih tailfin b tx TxFields _).
intros spec In;pose proof(YNe spec In)as Small.
change(Yl(Yj b)tx(record_offset spec)=Yl tailfin tx(record_offset spec)).
rewrite Frame;unfold Yl.
refine(proj2(proj2 Published)tx 72 _ _ _).
+left;lia.
+unfold YC;rewrite Yo by(pose proof(w2n_lt stop);lia);lia.
- refine(proj2(AtBuilder b Site Frame)_ _).
intros p0 k0(q&Iq&Wq&Rq&Tq&Seg)c0 l0 Piece.
pose proof(Each q Iq Wq Rq Tq)as(_&Private&_).
destruct(Private c0 l0 p0 k0 Piece Seg)as[Z|Z];[now right|now left]. }
exact(YV3 sys b bs tx arr _ _ RegistryB Arr(Yd5 sys before b bs tx Frame(Ycg sys tailfin before bs tx DriverRows Pub))). }
exact(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Path Site)Run Eval)).
- intros b q c len Eq Clear0 Seg.
destruct Source as(_&Db&Bb&WriteB&KeysB).
exact(YirA x tailfin before b bs pl rows n bo arr tx log buf msg fence first reservation stop(fun p k=>exists r,target_clear sys bs tx arr r/\YV r p k)c len(proj1(proj1(proj1 LiveX)))PassX Db Bb WriteB KeysB Eq Room Size(ex_intro _ q(conj Clear0 Seg))).
- exists before,mark,reservation,hm.
exact(conj Seen(conj Output(conj Inc(conj Hm Refresh)))).
Qed.
End QctM.
Module QctN.
Import QT2 QoJ QceX QceY Q7m Qnt Qjw Qrr QoV QaV Qq8 QoQ Qcy QlL Q77 QdJ QtQ Qfg QcA QOc Q58 QcfM QcfL QcfK QcfB QcfC Qc0 Qu8 QpH QcXm QcfP Qoo QcfO QcfJ Qsm QaS QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QcfQ QBA QBv QG4 QCL Qvu QeD QqU Qnq.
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
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qb3 QeP Qcb Qas Qb0 QT QU Qdv Qcc QjT Qan Qa4 QaG Qah Qbq QaR QQ QaH Qb6 Qac Qai Qb5 Qd7 QJ Qer QeJ Qou Q0Q QcYc Qlr Qha QiW QcO Qja QjB Qjx QcB QbS Qcd Qfv Qb1 QY QaQ QN Qgu QG Qa3 Qay QbV Qco Q5U Qya Q0B Qpi Qok QbU Qd3 QmB QaK Qf1.
Import QVN FrameIterationWork.
Import QcfT Qu4 Qccn Qcck Qccl Qccm Qel Qau QkO QZf QnO Qd6 Qccp QcfU QlH QYg QcWd QMD QcfZ Q7m QfY Qcdf QcWu Qat Qcu Qcdh Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Qct Qae Q73 Qg2.
Open Scope N_scope.
Import QnI Qms QcY0 QlL QcYW.
Local Opaque evaluate Yi guestAst.
Import QoI QnY QhP Qig Qcg1 QcZC Qsg QcD.
Import Qkx Qlr QaQ Qab Qae QQ.
Import QciW QciX Qcig Qcij QtQ QnI Qcik QT2 Qcoi QctD.
Import QfJ QcCi QceT.
Open Scope N_scope.
Theorem YjMQ input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns ws dir reservation(stop:word 64)before(floor:N):let bytes:=w2n stop-w2n reservation in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in let Live:=fun x=> (YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycr x in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start high ->YA QG.entry_call start high ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbT sys bo arr pl rows n bs cell ->YdS start sys bs arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->FLOOKUP(globals sys)Ybv=Some(ValWord buf) ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->Ykr launch child ->Yc8 launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Yce launch driver head ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n log ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->YbR start high ->Yif start pl ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) -> (forall x,reached driver head Yb8 x ->YbF x log) ->YjB head msg owns -> (Yoe(Yc9 head) ->Ypv head bs msg(Yc9 head)) -> (forall ev,YF head ev ->Ybh head ev msg) -> (forall ev,YF head ev ->Ybn head ev 16=0) ->Live head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->YnF owns head ->YiB sys(Yc2(Yic sys)) -> (forall key,FLOOKUP(globals sys)Ybv=Some(ValWord key) ->forall w q,Yaz sys w q ->Yiv bs key q) -> (forall q,target_clear sys bs tx arr q ->forall b len,YV q b len ->owns b len) -> (forall wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) ->let WideLive:=fun x=> (YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide reservation bytes/\Yaw x) /\Ycr x in WideLive head ->Yfw dir(w2n arr+128) (w2n tx)wide head ->YLy bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes wide start head high) ->w2n(YD bs)+64<=w2n log ->reached(Yh guestFn_process_unchecked_system_transaction)sys YeJ before ->Ya before(strlit "out")reservation ->w2n reservation+96<=w2n stop ->exists tailfin x,evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ Qbq.driver_prefix head x/\Yan Yar x=true/\lower<clock x/\ live_history Live head x/\YlB x dir/\ Y6y bs arr tx msg fence first dir x/\(Ycb x tailfin bs tx msg fence first/\account_snapshot head tailfin bs tx/\(YLa x tailfin tx/\Yb7 tailfin tx) /\Live x/\ YwT sys head x bs tx arr) /\ Ykn before bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yaz before w q ->Yl7 bs arr tx reservation q/\Yiv bs buf q) /\ (forall v prev w q,Yaz sys v prev ->Yaz before w q ->Yo5 tx prev q) /\ w2n msg+176<=w2n reservation/\ YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop/\ Yom tailfin before tx reservation/\ YpN(w2n reservation+96)tailfin before bs pl rows n bo arr tx log buf msg fence first/\ YbG before msg/\ Ym6 before bs pl rows n bo arr tx log buf ws dir floor reservation bytes/\ YlB before dir/\Yok before dir tx/\ (forall area,YiB sys(Yc2 area) ->YdG x dir area) /\ (forall area,YiB sys(Yc2 area) ->YdG before dir area) /\ YcO before bs.
Proof.
intros bytes D start lower Live Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds Digit Nib Sponge Low Sub Journal Query Initial Links Empty Init Own Room Target AreaEntry BufOrder PriorOwn Supply KeyGap Seen Output Size.
destruct(Ycm _ _ _ U0 P0)as(U&P).
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))as Path.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YioC input ctxt s0 k lower out sys fin ret bs pl rows n bo arr cell launch launched child head tx log(BuilderKeyBuffer buf)msg fence first D U P Out To Sys Cut Run Prior Cell Cache Lo(N.le_trans _ _ _ Sponge Low) (reached_trans _ _ _ _ _ _ Tail At)Active Quiet Group Call Head)as(SeedMeter&Root&Place&Fields).
destruct(Yicr input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields)as(After&Entry).
assert(Bound:w2n(YD bs)+64<=w2n arr+128).
{ destruct Prior as(_&_&_&hp&priorDir&parts&records&zones&keybuf&addr&_&_&_&_&_&B&_);exact B. }
assert(Geo:YbX bs tx log bo arr floor).
{ destruct Prior as(_& (idx&hp&key&j&block&tab&_&_&J&_&_&_&JEnd&Gap&_) &_).
rewrite Log in J;injection J as<-.
exact(conj Before(conj JEnd(conj Gap(conj Arr CatalogFloor)))). }
pose proof(path_mapped _ _ _ _ M Site)as Mhead.
assert(PL:w2n pl<=w2n arr+128)by(lia).
assert(Floor:w2n pl<=floor)by lia.
assert(Origin:YgO start driver head).
{ exists out;exact(conj Out(reached_trans _ _ _ _ _ _ To Path)). }
assert(HeadBound:forall bound,YiB sys(Yc2 bound) ->YdG head dir bound).
{ intros bound SeedBound.
pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
exact(Yirs head dir bound tx(proj1(Yio0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir bound SeedBound D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head ltac:(intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi)Account))). }
assert(InitialReads:YdG head dir(Yc2(Yic sys)tx) /\(forall m,Ya after(strlit "msg")m ->YbG head m)).
{ pose proof Group as(h&os&fs&ws0&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
pose proof(proj2(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_& (_&Account&_) &_).
refine(Yio0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log dir(Yic sys)AreaEntry D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _ Account).
intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct InitialReads as(Area&OrderHead).
pose proof(Yic2 head dir tx _ Area)as Seed.
destruct(Yick input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head)as((tf0&final0&result0&Child0&Drive0&End0) &_& (originWorld&originItem&PriorCache&HeadCache) &_).
assert(BufGap:forall hp w q,Yn sys hp ->Yb0 sys hp w q ->Yiv bs buf q).
{ intros hp w q Ptr C;apply(BufOrder buf BufKey w q).
destruct PriorCache as(h0&Pq0&Al0&Cap0&Base0& (K0&_)).
unfold Yn in Ptr,Pq0;rewrite Ptr in Pq0;injection Pq0 as<-.
rewrite(proj1 C)in K0;injection K0 as<-.
exact(ex_intro _ hp(conj Ptr(conj Al0(conj Cap0(conj Base0 C))))). }
pose proof(Yhbl sys head dir tx originWorld originItem Area PriorCache HeadCache)as ZoneHead.
pose proof(OrderHead msg Msg)as Warm.
rename owns into base,Live into BaseLive,Init into BaseInit,Target into BaseTarget,Query into BaseQuery,Sub into BaseSub,Own into BaseOwn.
destruct(YiNp head bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes base(proj1(proj1 BaseInit))Seed Warm CatalogFloor)as(hp&parts&records&zones&index&Hptr&Max&Frozen&G&Span).
set(owns:=fun b len=>base b len \/ (Qel.YeK head hp dir parts records zones b len \/Qau.YV index b len)).
set(Live:=fun x:state 64 HostMemory.HostMemory=> (YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycr x).
assert(Init:Live head)by exact(conj(conj(conj G(proj2(proj1(proj1 BaseInit))))(proj2(proj1 BaseInit)))(proj2 BaseInit)).
assert(Cover:Yfw dir(w2n arr+128) (w2n tx)owns head).
{ exists hp,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(Span b len Q)). }
pose proof(Supply owns(fun b len R=>or_introl R)Init Cover)as SupplyAt.
set(sel:=Yib5 head(w2n tx)owns).
pose proof(Yhbj sys head dir tx parts records zones index originWorld originItem Area Frozen PriorCache HeadCache)as CacheLayout.
pose proof(Yib7 head dir(w2n arr+128) (w2n tx)owns Cover CacheLayout)as Selected.
pose proof(Yib6 head(w2n tx)owns)as ClearHead.
assert(Incl:forall p len,sel p len ->owns p len)by(intros p len S;exact(proj1 S)).
assert(Sizes:forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx).
{ intros p len S;pose proof G as(h&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B p len(Incl p len S))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 S)))). }
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len R;left;exact(BaseSub x len R)).
assert(Own:owns reservation bytes)by(now left).
assert(Extend:forall q,Yca 20 base q ->Yca 20 owns q).
{ intros q(Fit&Read);split;[exact Fit|intros c X].
destruct(Read c X)as(b&len&R&C);exists b,len;exact(conj(or_introl R)C). }
assert(Query:YjB head msg owns)by(intros q Eq;exact(Extend q(BaseQuery q Eq))).
assert(Target:YnF owns head).
{ intros ev Act;destruct(BaseTarget ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(SubR:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len).
{ intros b len[B|[-> ->]];[exact(Sub b len B)|exact Own]. }
assert(Balance:YAV bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros a b op Here.
exact(YQV input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head a b op D U0 P0 Digit Nib Sponge Low Floor PL Origin Site Here Room SubR Bound Geo). }
assert(HeapWords:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k high Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high YrE).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YZS input ctxt s0 k high Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(Setters:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en high(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YrE u v/\Yaw v)).
{ intros en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu.
split;[exact(HeapWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
split;[exact(HighWords en Here Names x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)|].
assert(LocalOrigin:YgO start Qcu.finish_body en).
{ destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
exact(proj2(YII input ctxt s0 k high Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D U0 P0 Nib Sponge Low PL Floor SubR Bound Geo Names ltac:(split;reflexivity)LocalOrigin(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv Visit Tgt Code Len Small Range Exec CutY Gu)). }
pose proof(YieQ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head high Mhead Own Room Bound Geo Setters)as Pending.
  assert(ReadParts:forall cut,high<=cut ->YkO head cut Live -> (forall x,live_history Live head x ->Yan Yar x=true ->cut+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yar x=true ->cut+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdU Live head a cut ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf5 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdU Live head a(cut+1) ->Yf5 sel a) -> (forall a,reached driver head Ybo a ->YbF a log ->YGf a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo) /\ Y22 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head cut/\ covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel/\ history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut).
{ intros cut Le Fuel Heads Every Stored ClearCache.
assert(Uc:YB QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U0 p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YA QG.entry_call start cut)by(intros tag y sp fp S B;exact(P0 tag y sp fp S ltac:(lia))).
destruct(Ycm _ _ _ Uc Pc)as(Uplus&Pplus).
assert(Sc:YbR start cut)by(intros h T;exact(Seeds h ltac:(lia))).
assert(HeapWordsAt:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(history_setter_heap bs arr tx msg fence first)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HeapWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(HighWordsAt:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut YrE).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(HighWords en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(SettersAt:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(fun u v=>history_setter_heap bs arr tx msg fence first u v/\YrE u v/\Yaw v)).
{ intros en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec Time;exact(Setters en Here Names x y q len rv Hit Tgt Hq Hl Small Range Exec ltac:(lia)). }
assert(PublishSites:forall a,reached driver head Ybo a ->YbF a log ->YGf a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo).
{ intros a Here Names.
refine(YII input ctxt s0 k cut Ybo a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub Heads Incl(fun p len S=>proj2(Sizes p len S))Every(ClearCache sel ClearHead Sizes))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query Bound Heads Incl CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Heads Incl PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _))))))) (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcu.finish_body en ->YbF en log ->forall b len p,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->YC b len p ->YZR Qcu.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room b len p(Incl b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M(Qaw.Yac _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every Incl Stored CodeWords HeapWordsAt HighWordsAt)as BodyWords.
assert(LocalFinish:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge ReadA.
split.
{ destruct OriginA as(pre&Past&On&Tick&Same&Hist).
destruct(Heads pre Hist On Tick)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Tick(conj Same(conj Bank(Yi0h bs tx msg fence first pre Keys)))))). }
assert(OwnedReads:Yfw dir(w2n arr+128) (w2n tx)owns a).
{ exact(YQo a dir(w2n arr+128) (w2n tx)sel owns Incl ReadA). }
assert(TimeB:cut+1<=clock b)by lia.
destruct(Sc cut(N.le_refl _))as(_&_&_&_&_&_&Layout0&Clean0).
refine(YiZR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a ep cut Mhead Hit Geo Heads Stored OriginA LiveA Epi Kind _).
exact(YilC bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k cut head a ep b D Layout0 Uc Pc Clean0 Mhead Site Hit Done E TimeB OriginA Heads Epi Kind Arm(YiZg bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head a b ep cut stop sel OwnedReads ltac:(lia)Sub eq_refl Mhead Hit Geo Heads Stored Done E TimeB OriginA LiveA Epi Kind Arm Ge BodyWords(fun en z result child0 rec parent prev EntryE=>YilJ bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut Mhead Own Room Bound Geo SettersAt a ep en z result child0 rec parent prev OriginA LiveA Heads Every Epi Kind EntryE) (creation_covered bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>conj(proj1(Sizes p len S))(proj1(proj2(Sizes p len S))))Incl Mhead Room Bound SubR Geo Stored BodyWords Heads a b Hit Done E TimeB OriginA LiveA ReadA ep Epi Kind(actual_child_path a ep Done Epi Kind)Arm Ge))). }
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(fun p len S=>proj1(proj2(Sizes p len S)))Incl Mhead Room Bound SubR Geo Stored LocalFinish BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Incl Site Bound Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Incl Site Bound Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D Uc Pc Site Bound Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads Incl(fun p len S=>proj2(Sizes p len S))Stored(ClearCache sel ClearHead Sizes) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Uc Pc Site(N.le_trans _ _ _ Sponge PL)CatalogFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel input ctxt s0 k head cut D M Site Digit PL Bound Geo Writers)as Reads.
refine(conj PublishSites(conj _(conj LocalFinish Reads))).
refine(YisR bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel M Site PublishSites(Qaw.Yac _ _ _ D)ltac:(lia)ltac:(lia)ltac:(lia)_ Mhead Room Bound SubR Geo Stored LocalFinish BodyWords _).
- intros en Here Names p Cell0.
pose proof(proj1(proj1(proj1 Init)))as(_&_&_&_&_&_&_&_&Tx0&Fm0&Mf0&_).
refine(history_update_accounts input ctxt s0 k cut Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room fence(w2n first-w2n fence)p(Sub _ _(or_intror(conj eq_refl eq_refl)))ltac:(unfold YC in*;lia)ltac:(lia)).
+split;reflexivity.
+destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)).
- intros x Past OnX TimeX.
exact(YCt Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead Reads)x Past OnX ltac:(lia)). }
destruct(YieO bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k sys head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry SeedMeter Sys Path ltac:(rewrite Run;unfold lower in Cut;cbn[snd];lia)Log Pending(fun cut Le Fuel0 Heads0 Every Stored ClearCache x Hist On T=>let Read:=YCt Live head dir(w2n tx)cut(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head cut Mhead(proj2(proj2(proj2(ReadParts cut Le Fuel0 Heads0 Every Stored(fun r SeedR BoundR a O=>ClearCache r SeedR BoundR a(Ymu _ _ _ _ O)))))))x Hist On ltac:(lia)in conj(YQo x dir(w2n arr+128) (w2n tx)sel owns Incl Read) (ex_intro _ sel(conj Read(conj(ClearCache sel ClearHead Sizes x(ex_intro _ x(conj(YVy _ _ _ Hist) (conj On(conj T(conj eq_refl Hist))))))Incl))))SupplyAt)as(Fuel&Dispatch).
pose proof(YiZj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ymu _ _ _ _ O)))as Step.
destruct(YiZh bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance Entry Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ymu _ _ _ _ O)))as(Regions&Heads).
assert(Sites:(forall x,live_history Live head x ->Yan Yar x=true ->high+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdU Live head a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf5 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdU Live head a lower ->Yf5 sel a) -> (forall x,live_history Live head x ->Yan Yar x=true ->lower<clock x ->YwT sys head x bs tx arr) /\ YiZ7 Live head dir(w2n tx)high(w2n arr+128)sel/\ (forall x,live_history Live head x ->Yan Yar x=true ->lower<clock x ->Yfw dir(w2n arr+128) (w2n tx)sel x) /\ Y22 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ Y2d bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high).
{ intros Every Stored ClearCache.
destruct(ReadParts high(N.le_refl _)Fuel Heads Every Stored ClearCache)as(PublishSites&WarmArm&LocalFinish&Reads).
split.
{ intros x Past Enabled Time q Clear c len Seg LowC addr Inside.
destruct(proj1 Clear c len Seg)as(_&_&EndC).
refine(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads Selected x Past Enabled ltac:(unfold lower in Time;lia)c len _ LowC EndC addr Inside).
split;[left;exact(PriorOwn q Clear c len Seg)|split;[exact EndC|]].
intros v item(ht&_&_&_&_&World& (_&Field) &_&_&Ri)b size Piece.
pose proof HeadCache as(World0& (_&Field0) &_&_&Ri0).
rewrite World0 in World;injection World as<-.
assert(item=originItem).
{ refine(Ya9 head ht tx item originItem(YaQ _ _ _ Ri) (YaQ _ _ _ Ri0)_);rewrite Field0 in Field;now injection Field. }
subst item.
destruct(proj1(proj2(proj2 Clear)))as(w&prev&LivePrev&Apart).
destruct(live_cache_unique sys originWorld originItem w prev PriorCache LivePrev)as(-> & ->).
destruct(Apart b size c len Piece Seg)as[Prev|Next];[right|left];assumption. }
split;[exact(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)|].
split.
{ intros x H O T;exact(YCt Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)x H O ltac:(unfold lower in*;lia)). }
split;[exact WarmArm|].
assert(Inputs:YiXV bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(conj Fuel(conj Step(conj _ Dispatch))).
intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge.
assert(TimeB:high+1<=clock b).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Path Hit))as T.
rewrite Run,E in T;cbn[snd]in T;unfold lower in Cut;lia. }
refine(proj2(LocalFinish a b Hit Done E ltac:(lia)OriginA LiveA ep Epi Kind Arm Ge _)).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(YoC _ _ _ _ pre a Same(YCt Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Hist On ltac:(lia))). }
assert(Residual:YiMx bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns start head high).
{ refine(YiXW bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head high D U0 P0 Seeds(proj1 M)Site Digit Sponge Low Floor PL Sub Bound Geo Journal(proj1(proj1(proj1 Init)))Query Initial Links Empty Mhead Own Room Target Balance _ Inputs).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
assert(Finish:Q0B.Yil8 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high).
{ intros a b AtFinish Done E Cost(pre&Prefix&On&Time&Frame&Past)_ ep Epi TimeEp frames Storage.
exact(YwU pre a dir _ Frame(Y7B _ _ _ _ _(YCt Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected(history_reads_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns sel head high Mhead Reads)pre Past On ltac:(lia)))). }
refine(Yil9 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns head high Mhead Own Room SubR Geo Stored Finish PublishSites _).
refine(YiMy input ctxt s0 k high bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head head D U0 P0 Digit Nib Sponge Low Floor PL Origin Site _ Room SubR Bound Geo Empty Target _).
- constructor.
- exact Residual. }
destruct(Seeds high(N.le_refl _))as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Meter:YkO head lower Live).
{ intros x Past On Time;exact(Fuel x Past On ltac:(lia)). }
assert(Tables:forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x).
{ intros x((R&Link) &_).
exact(conj(proj1 R)(conj(Yex x bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
set(Extra:=fun x:state 64 HostMemory.HostMemory=>Y22 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ Y2d bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high/\ (forall a,YdU Live head a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) /\YwT sys head x bs tx arr/\YSQ x dir tx(dimword 64) /\YlB x dir/\Y6y bs arr tx msg fence first dir x/\ (forall bound,YiB sys(Yc2 bound) ->YdG x dir bound)).
assert(Ready:(forall x,live_history Live head x ->Yan Yar x=true ->high+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdU Live head a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf5 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdU Live head a lower ->Yf5 sel a) -> (forall last,live_history Live head last ->lower<clock last ->Y7Z head(clock last-1)) ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->live_history Live head x/\Live x/\Extra x).
{ intros Every Storage ClearCache Moves x Past On Time.
destruct(Sites Every Storage ClearCache)as(Protect&ReadSteps&ReachReads&WarmArm&Checks).
destruct(Yil7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init Checks x Past On ltac:(unfold lower in*;lia))as(Hist&Lx).
refine(conj Hist(conj Lx(conj WarmArm(conj Checks(conj Storage(conj(Protect x Hist On Time)_)))))).
assert(Away:Yf5 sel x).
{ apply(ClearCache sel ClearHead Sizes);exists x;refine(conj Past(conj On(conj _(conj eq_refl Hist))));lia. }
destruct(ReachReads x Hist On Time)as(h&ps&rs&zs&ix&Ptr&Fr&Cov).
pose proof Fr as(h0&Di&Lim&Name&Rdy).
pose proof(proj1 Di)as DirPtr;unfold Yn in DirPtr;rewrite Ptr in DirPtr;injection DirPtr as<-.
pose proof(proj1(Tables x Lx))as Rt.
split;[exact(YibB Live head dir tx high(w2n arr+128)sel Mhead Selected(YibA head dir _ tx Area)ReadSteps x Hist On Time)|].
split.
- split.
2:{ refine(YiZB Live head dir(w2n tx)high(w2n arr+128)sel Mhead Selected ZoneHead ReadSteps _ Moves x Hist On Time).
intros a Ha Oa Ta.
assert(Orig:YdU Live head a high)by(exists a;exact(conj(YVy Live head a Ha)(conj Oa(conj(N.lt_le_incl _ _ Ta)(conj eq_refl Ha))))).
destruct(Storage a Orig)as(frames& (w&q&_&_&C&_) &_).
exists w,q;exact C. }
exists h,ps,rs,zs,ix;refine(conj Di(conj Name(conj Rdy _))).
intros w q Q p len J;exact(Away w q Q p len(proj1(Cov p len J))).
- split.
2:{ intros bound SeedBound;exact(Yirt Live head dir bound(w2n tx)high(w2n arr+128)sel Mhead Selected ReadSteps(HeadBound bound SeedBound)x Hist On ltac:(unfold lower in*;lia)). }
exists h,ps,rs,zs,ix;refine(conj Ptr(conj _(conj Fr(conj _ _)))).
+destruct Rt as(h1&_&_&_&H1&_&Cap&_).
unfold Yn in H1;rewrite Ptr in H1;injection H1 as<-;exact Cap.
+refine(Yex x bs tx msg fence first _ owns Rt _).
intros p len J;exact(Incl p len(proj1(Cov p len J))).
+intros p len J;exact(proj2(Cov p len J)). }
destruct(YjML input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first owns Live Extra D Out To U P Cut Run Prior Cache BufStart BufEnd BufGap Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields Before Arr ltac:(assert(Min:88<=w2n YG)by(change(w2n YG)with 2701132496;lia);lia)Meter Query Journal Tables Heads Light LaunchReady Regions Layout Clean Ready)as(Every&b&pkt&tf&x&B&O&Fit&Child&Pr&On&Lt&H&Lx& (WarmArm&PaidSites&StorageExit&PriorLoop&Zone&ReadGap&ReservedReads&AtBound) &Pass&Publish).
assert(b=before)by exact(YDX sys b before(proj1(path_mapped _ _ _ _ M Sys))B Seen).
subst b;unfold Ya in O,Output;rewrite Output in O;injection O as<-.
assert(Forget:forall y,Live y ->BaseLive y).
{ intros y(((TablesY&Reg) &LinkY) &St).
exact(conj(conj(conj(Yex y bs tx msg fence first base owns TablesY(fun _ _ R=>or_introl R))Reg)LinkY)St). }
assert(BasePast:live_history BaseLive head x).
{ clear - H Forget;induction H as[|a b P IH Past O Run A B];[constructor|].
exact(history_next BaseLive head a b IH Past O Run(Forget a A)(fun T=>Forget b(B T))). }
pose proof(YiXR input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(Yint bs pl rows n bo arr tx log buf msg fence first head lower Live start Mhead Actions Heads Every)as NonLog.
pose proof(Yinn bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M U P Site After(N.le_trans _ _ _ Sponge Low)Before Query Meter ltac:(unfold lower;lia)Light LaunchReady(proj1 Mhead)ltac:(destruct G as(h&os&fs&hot&Ptr&_&Hi&_);exists h;exact(conj Ptr(conj(N.le_0_l _)Hi))) (fun z L=>proj1(proj2(Tables z L)))Heads Every NonLog)as Mutating.
pose proof(Yinl bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Sponge Low)Sub Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in*;lia))Mutating)as MemoryRows.
pose proof(Yinj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D M Site Digit Low Lo KeyGap ltac:(lia)Sub MemoryRows)as Readers.
pose proof(YinB bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head lower Mhead Readers)as Steps.
pose proof(YelE Live head bs tx lower Steps x H On Lt)as LoopRows.
pose proof(Ycg head x tf bs tx LoopRows(proj1(proj2 Pass)))as ToEnd.
exists tf,x.
refine(conj Child(conj Pr(conj On(conj Lt(conj BasePast(conj ReadGap(conj ReservedReads(conj(conj(proj1 Pass) (conj ToEnd(conj(proj2(proj2 Pass))(conj(Forget x Lx)PriorLoop))))_)))))))).
destruct(Publish stop owns Size(proj1(Tables x Lx))Own)as(Owner&Bands&Earlier&SourcePub&PacketFrame&Iterator&Transfer).
rewrite Child in Child0;injection Child0 as<-.
pose proof(YaP _ _ _ _ Path)as Time0;rewrite Run,Drive0 in Time0;cbn[snd]in Time0.
pose proof(Yi0r bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head final0 result0 high Mhead Own Room Init PaidSites Drive0 ltac:(unfold lower in*;lia))as(FinalReg&FinalLinks).
pose proof(YisS final0 tf before bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns(YI _ _ _ _ Drive0 Mhead)End0 Room Size Own FinalReg SourcePub)as PacketBefore.
assert(FinalWarm:YbG before msg).
{ assert(Continue:Yirw head msg high).
{ refine(Yis1 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init PaidSites Geo StorageExit _ _).
- intros a0 b0 Hit Done E0 TimeWarmChild Past0.
exact(WarmArm a0 b0 Hit Done E0 ltac:(unfold lower in TimeWarmChild;lia) (Ymu _ _ _(high+1)Past0)).
- refine(YisM bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns input ctxt s0 k head lower D U P Site Bound Geo Sub(fun z Past OnZ TimeZ=>Heads z Past OnZ ltac:(unfold lower in TimeZ;lia)) (fun z OriginZ=>StorageExit z(Ymu _ _ _ high OriginZ)) (N.le_trans _ _ _ Sponge Low)Query Empty(proj1 M)Meter(fun z Past OnZ TimeZ=>Every z Past OnZ ltac:(unfold lower in TimeZ;lia)) (fun j Tj=>Seeds j ltac:(unfold lower in Tj;lia))M Digit Sponge PL). }
refine(Yirz final0 tf before bs pl rows n bo arr tx log buf msg fence first reservation stop SourcePub End0 Room Size _).
refine(Yiry head final0 result0 high bs pl rows n bo arr tx log buf msg fence first floor Live Mhead Geo Drive0 ltac:(unfold lower in*;lia)Continue Warm _ StorageExit).
intros x0 Pr0 On0 Clock0.
destruct(Yil7 bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns head high Mhead Own Room Init PaidSites x0 Pr0 On0 Clock0)as(Past0&L0).
exact(conj Past0(proj2(proj1 L0))). }
destruct(Transfer dir ReservedReads ReadGap Zone)as(BL&SL&MoveBound).
assert(AtBuilder:forall area,YiB sys(Yc2 area) ->YdG before dir area)by(exact(fun area S=>MoveBound area(AtBound area S))).
assert(LinkBefore:YcO before bs).
{ assert(TailLinks:Yaw tf).
{ exact(Ycc final0 tf End0 FinalLinks). }
pose proof SourcePub as(RtT&DomT&ByteT&WriteT&KeysT).
pose proof RtT as(ht&_&_&_&_&_&_&_&_&_&_&_&BsT&TsT&_).
refine(YhgT tf before bs pl rows n bo arr tx log buf msg fence first reservation stop RtT _ BufEnd Room Size DomT ByteT WriteT KeysT _).
- change(w2n YG)with 2701132496 in Sponge;lia.
- exact(proj2(proj2(TailLinks bs tx BsT TsT))). }
refine(conj Owner(conj Bands(conj Earlier(conj Fit(conj SourcePub(conj PacketFrame(conj _(conj FinalWarm(conj PacketBefore(conj BL(conj SL(conj AtBound(conj AtBuilder LinkBefore))))))))))))).
assert(TxLo:w2n tx<=w2n reservation+96).
{ pose proof G as(_&_&_&_&_&_&_&_&Tx&Fence&_);lia. }
assert(BaseAddr:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (N.le_trans _ _ _ Sponge Low)).
assert(Alloc:YaK(w2n reservation+96)(globals head)).
{ destruct G as(h&os&fs&hot&Ptr&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(proj2(proj2(Fits reservation bytes Own)))as Room0.
exists h;split;[exact Ptr|split;[unfold bytes in Room0;lia|exact Hi]]. }
exact(Yinu input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first x reservation Live D Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell BaseAddr Before H On Lt(fun _ L=>proj2 L) (fun addr Seed0=>YinK bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live input ctxt s0 k D M Site Digit Low Before After(YinM bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia)) (fun _ z=>z) (YinP bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D M U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (YinS bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After M Query(fun z L=>conj(proj1(Tables z L))(proj2(proj2(Tables z L)))) (fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (YinW bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Meter M(fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (YinZ bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head lower owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query(fun z L=>proj1(Tables z L)) (fun z Past Enabled Time=>Heads z Past Enabled ltac:(unfold lower in Time;lia))Every(fun _ z=>z) (Yine bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After(proj1 Mhead)Alloc Query Light(fun z L=>proj1(proj2(Tables z L))) (fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z) (Yinh bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site(N.le_trans _ _ _ Sponge Low)Before After Query Light(fun z L=>proj1(Tables z L))Heads Every(fun _ z=>z) (Yinr bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)input ctxt s0 k head high owns Live Live D U P Site TxLo Query LaunchReady Tables Heads Every(fun _ z=>z) (Yins bs pl rows n bo arr tx log buf addr msg fence first(w2n reservation+96)head lower Live start Mhead TxLo Actions Heads Every))))))))))tf before Iterator).
Qed.
End QctN.
Module QctO.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas QT Q8d QbU QlD Qan QQ Qd6 QJ QcWs QcB QN QG Qat.
Open Scope N_scope.
Import alignment.
Import QcWt.
Local Opaque evaluate Yi guestAst.
Theorem history_set_code_word {F}(start en:state 64 F)lower root(bs pl rows n bo arr tx log buf ws dir:word 64)floor(msg fence first packet stop:word 64) (protected:word 64->N->Prop) (watch:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root en ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->w2n YG<=w2n watch ->(exists b n,protected b n/\YC b n watch) ->let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b size,base b size ->protected b size) -> (forall wide:word 64->N->Prop,(forall b l,protected b l ->wide b l) ->YiYj root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide watch) ->YiYg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected watch root.
Proof.
intros M Addr Root Sponge Floor Arr Low Before base Protect Updates.
intros x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut((Rx&Catalog) &Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(Yrm x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yca 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;apply Sub,Protect;exact H).
exact(YiYk root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start watch M Addr Root ltac:(apply Broad;left;left;left;right;right;right;right;right;auto) (Broad _ _(or_intror(conj eq_refl eq_refl)))Sponge Floor Arr ltac:(lia)ltac:(destruct Before as(b&l&O&C);exists b,l;exact(conj(Sub b l O)C)) (Updates wide Sub)x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
Qed.
End QctO.
Module QctP.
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
Import alignment.
Import panLang.
Import QaC QhV QfJ Qf7 Qas QZ QT QUl Qdv QbU Qec Qaa QQ QZm Qac QaV Qab QFe Q4i QyO Q4m QcB Q4b Qkq QZd Qat Qay QaT Qae Qbs Qa0 QE7 Qco QbMG QaQ Qkf.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem history_clear_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in let key:=YD bs in mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbF en log ->YbX bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n bo ->forall watch,((exists region size,owns region size/\YC region size watch/\w2n bo<=w2n region) \/scratchStart<=w2n watch) ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End watch Watch Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QhV.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yo by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlH;lia).
assert(Above:w2n bo<=w2n watch).
{ destruct Watch as[(region&size&_& (LoW&_) &L0)|H];[lia|change(w2n h<=scratchStart)in Max;lia]. }
set(P:=fun s:state 64 F=>reg s/\Yaw s/\Yl s tx 32=Yl en tx 32/\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0&B0&_&C0);exact(conj(conj A0 B0)C0)).
refine(YhoP en t P ret Map Run _ _ _(conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E(R&W&Cell&Kept);split;[exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Ycc s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(Yl(Yj z)tx 32=Yl en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell&Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(YuA s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yl;rewrite Mem;auto].
- intros b u v value Kind At Eval(R&W&Cell&Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(YnC en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
pose proof(Yqf u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(Yd3 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+destruct(YhoT en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(YiYZ en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ destruct Watch as[(region&size&Held&Piece&_)|High].
- now rewrite(Cells region size watch Held Piece).
- exact(eq_trans(Yfsa en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value watch Map Layout At Eval High)Kept). }
unfold Yl;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YC;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YjT u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(YhoS u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yn v hp)by(unfold Yn;now rewrite G).
refine(YON u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|right;lia]].
unfold Yl;rewrite Cells;[exact Cell|right;lia].
+destruct(YZu en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yl u tx 32=Word tab)by(now rewrite Cell).
assert(Names:YbF u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YiYY u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ destruct Watch as[(region&size&Held&Piece&_)|High].
- rewrite(Cells region size watch Held Piece);[exact Kept|lia].
- exact(eq_trans(Yfsb en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value watch Map Layout Ts Cell Lo ltac:(lia) (proj1 Names)(proj2 Names)At Eval High)Kept). }
unfold Yl;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YC;lia|lia].
Qed.
End QctP.
Module QctQ.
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
Import alignment.
Import panLang.
Import QaC QfJ Qas QT QIq QHR QU Qdv QbU QQ Qac Qd6 QJ QaV QFe Q2Z QcB Qkq Q0K QNX Qae Qbs Qa0 QE7 Qco Qat Qab QbLa QbMG QaQ Qkf.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem history_commit_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbF en log ->YbX bs tx log bo arr floor ->forall watch,((exists region size,owns region size/\YC region size watch/\w2n bo<=w2n region) \/scratchStart<=w2n watch) -> (forall u v value,reached commit en clear_storage u ->reg u ->Yaw u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v -> (reg v/\Yaw v) /\memory v watch=memory u watch) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo watch Watch Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s/\Yaw s) /\memory s watch=memory en watch).
refine(Y13 en t P ret Map Run _ _ _(conj(conj Init Links)eq_refl)).
- intros s z E((R&W) &Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s z E W).
- intros s z Ms Data Dom Byte((R&W) &Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YuA s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval((R&W) &Kept).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(Yqf u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(Yd3 u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzq en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(YyM en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(YnC en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbF u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YiYa u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YZv tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YZv;cbn[List.In];tauto)ltac:(unfold YZv;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
destruct Watch as[(region&size&Held&Piece&Above)|High].
*rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(_&JB&BA&_);destruct Piece;lia].
*destruct Geo as(Lo&Hi&Arr&Tx&_).
exact(eq_trans(Yfqb en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value watch Map Layout Lo ltac:(lia) (proj1 Names)(proj2 Names)At Eval High)Kept).
+destruct(Clear u v value At R W Eval ltac:(lia))as(New&Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End QctQ.
Module QctR.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QfJ Qas QT QU Qdv QbU QlD QQ Qac QbLw Qd6 QJ QaV QcWt QFe Q2Z QcH0 QcB Qkq QY QN Qat Qbs Qa0 Qco.
Open Scope N_scope.
Import alignment.
Import QcWu.
Local Opaque evaluate Yi guestAst.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).
Lemma history_code_updates:mapped entry -> (forall b n,Yaj(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbX bs tx log bo arr floor ->YbF entry log ->YW9 root ->w2n msg+176<=w2n packet ->forall b l,owns b l ->w2n bo<=w2n b ->YC b l watch ->QcWu.YZR root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->YiYj root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=Yaj owns hash top).
set(reg:=fun st:state 64 F=>YbE st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yaw x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yca 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(Yfr7 site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links)eq_refl))).
- intros x y E((R&W) &Prev);split;[|now rewrite(f_equal memory E:memory y=memory x)];split;[exact(Ygz x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys((R&W) &Prev);split.
2:{ pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+refine(Yhr x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(YuA x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &Word0)Run.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yca 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(Y0d hash top hash 32 Al(Ymf _ _) (N.le_refl _)Fit a W). }
pose proof(YmB root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YiYa x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y7u tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y7u;cbn[List.In];tauto)ltac:(unfold Y7u;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch(or_introl Owned0)Cell);[exact Word0|destruct Geo as(_&JB&BA&_);destruct Cell;lia].
- intros body x out v Kind Visit K(R&Word0)Run;pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia))as(New&Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End QctR.
Module QctS.
  Import Qya.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas QT Qdv QbU QlD Qan Qah QQ Qac Qai QbLw QJ QYN QZI QcH0 QcB Qj5 QY QG Qd3 Qay QqP.
Open Scope N_scope.
Import alignment.
Import QcWo QcWp Qcdc Qat QN QcWu QctP QctQ QctR.
Local Opaque evaluate Yi guestAst.
Theorem history_update_accounts input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b n,Yaj(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor ->YbF entry log ->YW9 root ->YgO start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->forall region size watch,owns region size ->YC region size watch ->w2n bo<=w2n region ->YZR root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yaj(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(YmB root entry _ x log(proj1 M)Stable To J)as Names.
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo1 input ctxt s0 k out0 _ u D Out(reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(YmB root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:YgO start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiMK _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query)) (YiML _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&TF&FM&_).
destruct(YikR _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))ltac:(intros q ->;destruct Geo as(GA&GB&_);destruct Cell;lia)ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End QctS.
Module QctT.
  Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qas Q8d Qdv Qaw QbU Qan Qah QQ Qai QJ QMD Qya QN QG Qay Qd3 QVN Qcdf QcWu QcWt QcB QaQ Qat QU Qb3 Qkf QT Qco Qad Qac.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import QcWu QcWt QctO QctR QctS.
Local Opaque evaluate Yi guestAst.
Theorem history_publication_heap input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor ->YbF en log ->YW9 root ->YgO start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->forall x y hp len rv,reached root en(Yh guestFn_set_code)x ->YYJ bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->Yaw x ->Ycb x y bs tx msg fence first/\ forall more,Y7 x bs tx msg fence first more ->forall b l watch,more b l ->w2n bo<=w2n b ->YC b l watch ->memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(Rx&Catalog)Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof Geo as(GeoA&GeoB&GeoC&GeoD&GeoE).
assert(KeyArr:w2n(YD bs)+64<=w2n arr+128)by lia.
split;intros more Tgt;set(wide:=fun b size=>protected b size \/more b size);pose proof(Yrm x bs tx msg fence first protected more Rx Tgt)as Tables;assert(Sub:forall b size,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)by(intros b size O;left;exact(Protect b size O)).
- pose proof(YII input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Sub KeyArr Geo Names Stable Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Post&_) &_).
exact(Yd3 y bs tx msg fence first wide more(fun _ _ O=>or_intror O)Post).
- intros b l watch O Low Cell.
refine(history_set_code_word start en lower root bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch M(Qaw.Yac _ _ _ D)Root ltac:(lia)ltac:(lia)ltac:(lia)ltac:(destruct Cell;lia) (ex_intro _ b(ex_intro _ l(conj(or_intror O)Cell)))Sub _ x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
intros expanded Next.
refine(history_code_updates root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded watch Me(fun q size H=>Next q size(Sub q size H))Geo Names Stable Room b l(Next _ _(or_intror O))Low Cell _).
exact(history_update_accounts input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded D U P Nib Sponge Bl Arr Floor(fun q size H=>Next q size(Sub q size H))KeyEnd Geo Names Stable Origin Root Room b l watch(Next _ _(or_intror O))Cell Low).
Qed.
End QctT.
Module QctU.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfJ QU QaF FrameIterationWork QQ QaH Qac Qb5 QJ QcB Qkq QN Qae Qbs Qco.
Import Qbq Qb6 QaR Qa4 QbT Qkr QaB Qcn Qaf Qab Qad Qao Qha Qlr Qcm Qfh Qu4 Qo0 Qat Qa8 QlT QdB Qau Qb2 QkO Qtr QcTK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 F=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Lemma older_read_keep(x y:state 64 F)hp:L x ->Limit x ->Yn x hp ->w2n hp<=w2n Yy -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h&parts&records&zones&index&Ptr&Frozen&Span).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top&_&_&_&P&_&_&_&T&Fm&M&End&_).
unfold Yn in P;rewrite H in P;injection P as<-.
intros b len(_&_&Stop)a[Lo Hi];apply Words;lia.
Qed.
Definition history_read_sites(s:state 64 F)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Lemma read_keep_same(x y a b:state 64 F):Yj a=Yj x ->Yj b=Yj y ->Keep a b ->Keep x y.
Proof.
intros E D(hp&parts&records&zones&index&H&Max& (h&Dir&Reads&Name&Ready) &Words).
exists hp,parts,records,zones,index.
split;[change(Yn(Yj x)hp);now rewrite<-E|split;[exact Max|split]].
- exists h;split;[exact(YuU a x h dir parts records zones(eq_sym E)Dir)|].
change(Y7p(Yj x)h dir parts records zones(w2n tx) /\ FLOOKUP(globals(Yj x))(Yag false)=Some(ValWord(Yq index)) /\ YaD(Yj x)h index).
rewrite<-E;auto.
- intros base len Piece addr In.
change(memory(Yj y)addr=memory(Yj x)addr);rewrite<-E,<-D.
exact(Words base len Piece addr In).
Qed.
Definition history_observed_step(s:state 64 F)lower:=forall x y,Qbq.driver_prefix s x ->live_history L s x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.
Theorem history_observed_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish&Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yj y0=Yj x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Ygz x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y0 E W). }
assert(Lf:forall x y0,Yj y0=Yj x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya7(Yj y0)ev rec);now rewrite E]]]]. }
destruct(Yfe _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Ycl s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiQf driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdU L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcU(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin(Lf pre mid Frame Old) (Lf(YcU(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (YoC dir(w2n bo) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybj(YaX(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YT9 a out Body)as(op&Fetch).
assert(Origin:YdU L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(Yks(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(Yfd a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YGU a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(YoC dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YxS L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(Yks(dec_clock pre)out pc)out eq_refl Next) (YoC dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)).
Qed.
  Theorem history_reads_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->YiZ7 L s dir(w2n tx)lower(w2n bo)sel.
Proof.
intros M Sites x y Prefix Past On Run Next Time A B Bound.
destruct(history_observed_from_sites s lower M Sites x y Prefix Past On Run Next Time A B Bound)as(hp&_&_&_&_&H&Cap&_&Words).
destruct Bound as(h&ps&rs&zs&ix&Ptr&Frozen&Cover).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,ps,rs,zs,ix;refine(conj H(conj Cap(conj Frozen _))).
intros b len Piece;exact(Words b len(Cover b len Piece)).
Qed.
Theorem history_observed_prefix(s:state 64 F)lower:mapped s ->history_read_sites s lower ->Limit s ->forall x,live_history L s x ->Yan Yar x=true ->lower<clock x ->forall b len,sel b len ->w2n bo<=w2n b ->w2n b+len<=w2n tx ->forall p,YC b len p ->memory x p=memory s p.
Proof.
intros M Sites Seed x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(YCt L s dir(w2n tx)lower(w2n bo)sel M Seed(history_reads_from_sites s lower M Sites)a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End QctU.
Module QctV.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QU QaF FrameIterationWork QQ QaH Qac Qb5 QJ QcB QN Qae Qbs Qco.
Import Qbq QaR Qa4 QY Qab Qad Qao Qha Qlr Qfh Qat Qa8 QdB Qau.
Import SourceSemantics.
Import HostMemory.
Import Qcck Qdv Q0J QbVc QbVh Qgw QG Qgu Qag Qa7 Qayy Qzm Qay Qby QbEC Qgr QkO Qtr QctU.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 F=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Lemma band_read_keep(x y:state 64 F):L x ->Limit x ->w2n bo<=floor -> (forall a,w2n bo<=w2n a ->w2n a+8<=w2n tx ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp&parts&records&zones&index&H&Frozen&Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h&os&fs&ws0&Ptr&_&Max&_).
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_&Base&End);apply Words;lia.
Qed.
End Driver.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->YH7(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Theorem history_reads_from_writers input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->Yif start pl ->w2n pl<=w2n bo ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor ->history_writer_sites s lower ->history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl&End&Gap&Arr&Floor) (Fin&Writers).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Yk3 op))as[Ar|Ar].
{ destruct(YgJw input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgJm start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgBF a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YLM input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk1 input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y9d input ctxt s0 k a b ev rec kb(YD bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;[unfold YUZ;lia|lia].
Qed.
End History.
End QctV.
Module QctW.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QU QaF FrameIterationWork QQ QaH Qac Qb5 QJ QcB QN Qae Qbs Qco.
Import Qbq QaR Qa4 QY Qab Qad Qao Qha Qlr Qcm Qfh Qat Qa8 QdB Qau.
Import SourceSemantics.
Import HostMemory.
Import Qcck Q0J Qgw QG.
Import Qccl QcSE Qgx QeO QmB BBCopy QhP Qai Qan Qgk.
Import Qd0 QcL2 QcL3 QbOZ QbB4 QbN QbW Qaw Qbz QbE Qar Qci QkO Qtr QctU QctV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_mutation_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
  Theorem history_memory_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n bo ->w2n bo<=floor ->YkO head lower L -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_mutation_sites head lower ->history_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads(Finish&Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)YfS))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)Yn5))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) & ((_&Full) &Floors&_) &_).
assert(Chain:YaH pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YN7(Yj a)ev rec l)by(rewrite Eq;exact(YfzX pre ev rec tail l Fr Inv)).
pose proof(Yi39 pre a ev msg rec l(f_equal(@memory 64 _)Eq) (Floors ev rec tail Chain ev rec(or_introl eq_refl))Logs)as After.
pose proof(proj1(YHu start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymi start pre Yb8 lower M(Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Ycl head pre Prefix))ltac:(lia))as A.
assert(Arena:YZ a)by(change(YZ(Yj a));now rewrite Eq).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Bf:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YHm a ev l hp(fun x=>w2n x+8<=w2n tx)).
{ change(YN7 a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi36 start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;exact(W x Hi). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ynd a(w2n op)).
{ unfold Ynd.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YHu start a pre(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiMv input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End QctW.
Module QctX.
  Import QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qd0 QfJ QeO Qgw Qas QU Qdv QbW QaF FrameIterationWork Qa4 QaE QaR QaH Qbz Qb5 Qcn QJ Qab Qfh Qccm Qlr QhP Qha QcJw QcRx QcB Qkq QY QN Qat Qau QG Qay Qae Qco Qad.
Import QkO QeP Qtr QctW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Lemma history_journal_words a b:Y7 a bs tx msg fence first sel ->Limit a ->w2n(YD bs)+64<=w2n bo ->w2n log+YP<=w2n bo -> (forall x,w2n bo<=w2n x ->w2n x+8<=w2n tx ->journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Frozen&_)Key End Words.
assert(Max:w2n hp<=w2n Yy).
{ pose proof Group as(h&_&_&_&Ptr&_&Max&_);unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact Max. }
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd&U);destruct Piece as(Piece&Lo&Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _(ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
right;split;[lia|left;lia].
Qed.
Definition history_table_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->Keep a b).
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_table_sites head lower ->history_mutation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Key(Bl&End&Gap&Arr&Floor)Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b(Yex a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound Key ltac:(lia)).
intros x _ _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x D(reached_trans _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
End History.
End QctX.
Module QctY.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qgj QdE QU Qdv Qtc QfK FrameIterationWork QQ QJ Qfh QcX1 QkO Qf1 Qnp QN Qat Qau Qae Qco Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Finish.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words(a b:state 64 F)frames:mapped a ->Yaw a ->YbX bs tx log bo arr floor ->YfZ bs pl rows n bo arr tx log buf msg fence first a frames ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) -> (forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo a Ygg ep ->evaluate(Ygg,ep)=(None,b) ->forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YC base len p ->memory b p=memory ep p) -> (forall base len,sel base len ->24<=len) ->Yfw dir(w2n bo) (w2n tx)sel a ->exists hp parts records zones index,Yn a hp/\w2n hp<=w2n Yy/\ YrD a dir(w2n tx)parts records zones index/\ (forall base len,(sel base len/\w2n bo<=w2n base/\w2n base+len<=w2n tx) ->forall p,YC base len p ->memory b p=memory a p).
Proof.
intros M Links Bounds Storage Done Run Child Sizes(hp&parts&records&zones&index&H&Frozen&Span).
pose proof Storage as((ws&item&_&_&_&Tables) &_).
destruct(Yetv a b Done Run)as(ep&_&Epi&Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _(conj Frozen _))).
- destruct Tables as(h&_&_&_&Q&_&Max&_).
unfold Yn in Q;rewrite H in Q;injection Q as<-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick&Low&High).
transitivity(memory ep p).
+destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*now rewrite(YNY _ _ Root).
*exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+exact(YiZC a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Storage Epi base len ltac:(destruct Bounds as(_&JB&_);assert(88<=QaE.YP)by(vm_compute;discriminate);lia) (Sizes base len Pick)High p Cell).
Qed.
End Finish.
End QctY.
Module QctZ.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qd0 QfJ QeO Qgw QdA Qas QZ QU Qdv QbW Qan QaF FrameIterationWork Qa4 QbN QaG QmH QaR QaH Qbz Qai Qb5 Qcn QJ Qab Qaj Qfh QkO Qccn Qcco Qlr QhP Qha QT1 Qki Qja QjB QcB Qkq QY QN Qat Qau QG Qa3 Qay Qae Qco Qad.
Import Qtr QctX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_after_self(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->Keep a b).
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor ->w2n YG<=w2n bs ->YjB head msg owns -> (forall ev,YF head ev ->Ybn head ev 16=0) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_after_self head lower ->history_table_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16).
{ intros ev Active;destruct(Yeqx a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybn a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybn,Yl in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_& [Targets _] &Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(YvB a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail Targets Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yy)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P(reached_trans _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(YfA bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End QctZ.
Module Qcta.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qd0 QfJ QeO Qgw Qas QU Qdv QbW QdU QaF FrameIterationWork Qa4 QbN QaG QmH QaR QaH Qbz Qiv Qai Qb5 Qo9 Qcn QJ Qab Qaj Qccj Qfh QkO Qccp Qlr QhP Qha Qlq QcB Qkq QY QN Qat Qau QG Qa3 Qae Qco Qad.
Import Qzy Qay.
Import QmB BBCopy QbE.
Import Qccr QlH Qf1 Qccs Qpy QdA Qki Qja QjB QaC Qud Qah QeP Qcct QdE Qgj QfK Qac Qao Qtr QdX QctY QctZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_other_dispatch(s:state 64 HostMemory.HostMemory)lower:= (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->w2n op<>84 -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->w2n op<>85 ->Keep a b).
Definition history_after_account(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo a Ygg ep ->evaluate(Ygg,ep)=(None,b) ->forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YC base len p ->memory b p=memory ep p) /\ history_other_dispatch s lower.
Theorem history_account_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor ->YjB head msg owns -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yi ->YkO head lower L ->Yrp start(lower+1) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) -> (forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) -> (forall a,YdU L head a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall a,YdU L head a(lower+1) ->Yf5 sel a) ->history_after_account head lower ->history_after_self bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub CodeStart Fuel Lights Heads Incl Sizes Stored ClearCache(Fin&Sites).
split.
{ intros a b At Done Run Time Origin Live Next LimitA.
assert(Here:YdU L head a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a Here)as(frames&Storage).
exact(history_finish_words bs pl rows n bo arr tx log buf msg fence first dir floor sel a b frames(path_mapped _ _ _ _(conj CodeStart(Qah.YQ _ _ _ D)) (reached_trans _ _ _ _ _ _ Root At)) (proj2(proj1 Live))Bounds Storage Done Run(Fin a b At Done Run Time Origin Live Next LimitA) (fun p len S=>proj1(Sizes p len S))LimitA). }
destruct Bounds as(_&JL&BO&_).
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
assert(Cases:((((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84) \/ (w2n op=85/\forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YxY(lower+1)a ev rec)) \/Keep a b).
{ destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) \/w2n op=84))as[Kind|Else];[left;now left|].
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
- left;right;split;[exact Yes|].
destruct Lights as(_&_&_&_&_&Ready&_).
exact(Yijk start head a b L lower op 85 _ Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes).
- right;exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)ltac:(tauto)Operands Diff No85). }
destruct Cases as[Kind|Done];[|exact Done].
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygk pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yg6 start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(YiH pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->Yer a).
{ intro Code;exact(proj1(YHu start a pre CodeStart(reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yy)with scratchStart in Max.
destruct Kind as[Kind|(Byte85&Memory)].
2:{ rewrite Byte85 in Fetch.
assert(Here:YdU L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail Targets Chain Missing)). }
refine(history_store_dispatch input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel D(reached_trans _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live)) (YfA bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage(Yex a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>proj2(Sizes p len0 Q))Sponge(Yex b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)c len addr Own ltac:(lia)WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(Ywt input ctxt s0 k a bs tx log D(conj CodeStart(Qah.YQ _ _ _ D)) (reached_trans _ _ _ _ _ _ Root At)Bs Ts Jname Fit). }
destruct Kind as[Kind|Byte].
2:{ rewrite Byte in Fetch.
assert(Here:YdU L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Owner&_).
exact(history_sload input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak D(reached_trans _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA Owner sel Away Sizes owns R c len addr(Incl c len Own)Own ltac:(lia)WordIn). }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Kind Copy BufA(reached_trans _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qcta.
Module Qctb.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qd0 QeO QcI QbW QaF Qa4 Qao QaG QmH QgZ QaR QaH Qb5 QJ Qaj QcfU Qfh Qtr QkO Qlr Qha QdX QcB QN Qat Qau QG Qa3 Qae Qco Qad Qcta.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_launch_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->List.In(w2n op)Yo9 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->Keep a b.
Definition history_destruct_words(s:state 64 HostMemory.HostMemory)lower:=forall a b,reached driver s Yz a ->eval a Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a -> (forall ev,YF a ev ->0<Ybn a ev 16) -> (forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YuX a ev rec) ->Keep a b.
Lemma history_last_writers start head lower:reached QG.entry_call start driver head ->Yrp start(lower+1) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YbZ start x) ->history_launch_words head lower ->history_destruct_words head lower ->history_other_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros Site(_&_&Ready&_)Heads Launch Destroy a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound N93 N71 N49 N63 N59 N60 N84 Operands Diff N85.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(Yijk start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
unfold YfS in Writer;unfold Yn5 in NotLog;unfold Yo9.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End History.
End Qctb.
Module Qctc.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QfJ QdA Qas QbW Qa4 QaG QbE QaR QaH Qbz Qiv Qai Qb5 Qcn QJ Qab Qaj Qfh Qcfb QkO Qlr QhP Qha QfY QcB Qkq QY QN Qat Qau QG Qay Qae Qla Qco Qad Qd0 QmH QaF QQ Qtr Qrt QqA Qaw Qah Qcfj Qa3 Qctb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_paid_creation_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->Keep a b.
Theorem history_quiet_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n bo -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) ->history_paid_creation_words head lower ->history_launch_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold Yo9 in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(Yyy a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YvP start a lower M(Qaw.Yac _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|exists c,len;exact(conj(Incl c len Own)WordIn)]]].
Qed.
End History.
End Qctc.
Module Qctd.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QfJ Qrt QdA Qas QT Qdv QqA Qaw QbW QaF FrameIterationWork Qa4 Qao QbN QaG QbE Qah QmH QaR QQ QaH Qbz Qiv Qai Qb5 Qcn QJ Qab Qaj Qfh Qtr Qcfr Qcfk QkO Qlr QhP Qha Qki QcO Qja QjB QcB Qkq QY QN Qat Qau QG Qa3 Qay Qae Qla Qco Qad.
Import Qcfs Qctc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_creation_words(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->(w2n op=240 \/w2n op=245) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->Keep a b.
Theorem history_paid_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YbR start lower ->YbX bs tx log bo arr floor ->YjB head msg owns ->w2n(YD bs)+64<=w2n bo -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) ->history_creation_words head lower ->history_paid_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
tauto. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(Yyy a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YvP start a(lower+1)M(Qaw.Yac _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail Targets Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
pose proof(proj1(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query))))as Paid.
pose proof(Yio9 start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&_).
exact(history_paid_dispatch_word owns c len addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T(YfA bs tx msg fence first pre a ev Eq Target)Jname Fields R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)).
Qed.
End History.
End Qctd.
Module Qcte.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qrt QT QqA Qaw FrameIterationWork Qao Qah QQ Qcfk QcO Qa3.
Import QfJ QdA Qas Qdv QbW QdU Qa4 QbN QaG QbE QaR QaH Qbz Qiv Qai Qb5 Qo9 Qcn QJ Qab Qaj Qfh Qcfb QkO Qlr QhP Qha Qlq Qki QfY Qja QjB QcB Qkq QY QN Qat Qau QG Qay Qae Qla Qco Qad Qcfs Qcfy QkQ Qcl Qcfz Qctb Qctc Qctd.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Theorem history_creation_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YbR start lower ->YbX bs tx log bo arr floor ->YjB head msg owns ->w2n(YD bs)+64<=w2n bo -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) ->history_creation_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Incl.
intros a b op Edge0 At Fetch No Kind E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(Yyy a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YvP start a(lower+1)M(Qaw.Yac _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail Targets Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(_&Cr&Warm&_).
pose proof(YioA input ctxt s0 k head a b L lower op D U P Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_&JL&BO&_).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygk pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yg6 start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(YiH pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(proj2(proj1 Live)bs tx Bs Ts)as(Fields&TxRows&_).
refine(history_creation_dispatch_word owns c len addr root stack tail l input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D R(Incl c len Own)WordIn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fetch U P Site Kind E ltac:(lia)Nest Xa Arena BufA Layout(YfA bs tx msg fence first pre a ev Eq Target)Res Ready _ _ Jname Fields TxRows).
- rewrite !Ybt;exact(f_equal panSem.Word(proj1 Child)).
- intros h0 P0.
destruct(YyQ a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybt|exact Ra].
Qed.
End History.
End Qcte.
Module Qctf.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QaC QfJ Qqq QdA QeP Qas Qdv QbW QdU Qa4 QbN QaG QbE Qzy QaR QaH Qbz QhM Qiv Qai Qb5 Qo9 Qcn QJ Qab Qaj QlH Qfh Qcfa Qcfb QkO Qlr QhP Qha Q6J Qlq Qki QfY Qf1 Qja QjB QcB Qkq QY QN Qat Qau QG Qay Qae Qla Qco Qad Qctb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n bo<=w2n b/\w2n b+len<=w2n tx) ->forall a,YC b len a ->memory y a=memory x a).
Theorem history_destruct_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor ->YjB head msg owns -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall c len,sel c len ->owns c len) -> (forall c len,sel c len ->24<=len/\w2n c+len<=w2n tx) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdU L head a(lower+1) ->Yf5 sel a) ->history_destruct_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Incl Sizes Every ClearCache.
destruct Bounds as(_&JL&BO&_).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
pose proof(ClearCache a Origin)as Away.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) & [Targets _] &Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygk pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yg6 start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(YiH pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail Targets Chain Missing)). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(Yg6 start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaH a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(YhF pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
refine(history_destruct_head sel c len addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp D U P Site Fetch E ltac:(lia)Layout(proj2(proj2(proj2 Links))) (YfA bs tx msg fence first pre a ev Eq Target)Jname(Fields ev rec Entry Fr Space)Bl End Ca Nest Xa H BufA Res(Ys3 pre a bs tx msg fence first ev Eq Log) (YzE pre a msg Eq Pack)(YB9 pre a bs tx msg fence first Eq Owned)Storage(Yex a bs tx msg fence first sel owns R Incl)Away(fun p len0 Q=>or_introl(proj2(Sizes p len0 Q)))Own WordIn ltac:(lia)).
Qed.
End History.
End Qctf.
Module Qctg.
  Import QaR QcI Qbq Qa4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC QfJ Qas Qgj QdE QU Qdv QbU Qcu QfK QzJ FrameIterationWork QaU QQ QaH Qac Qb5 QJ Qab QcSJ QcSO QcST QcSQ QcSR QkO Qlr Qnt Qf1 QcO QcB Qkq QN Qat Qco.
Import Qok QcWV QcKF QbJ QbK QY QcWY QcWW QcWZ QMD QcWa QNq QG QaG.
Import QcWb SiteTracker.
Import Qay QcWc Qao QcWd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Local Abbreviation YiXz:=(QcWd.YiXz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation YiY0:=(QcWd.YiY0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Definition finish_body_words(s:state 64 F)lower(sel:word 64->N->Prop):=forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a lower ->L a ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo a Ygg ep ->evaluate(Ygg,ep)=(None,b) ->G ep ->forall en r z,reached Ygg ep Qcu.finish_body en ->child_run YHQ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->Yj en=Yj ep ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->Yi0d en bs tx msg fence first ->YiXz en lower/\ forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YC base len p ->YiY0 en lower p.
  Definition covered_finish_inputs(start s:state 64 F)lower sel:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a lower ->L a ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->evaluate(Ygg,ep)=(None,b) ->G ep ->Yfw dir(w2n bo) (w2n tx)sel a -> (exists pre,Qbq.driver_prefix s pre/\Yan Yar pre=true/\ lower+1<=clock pre/\Yj a=Yj pre/\YbZ start pre/\ Yi0e pre bs tx msg fence first) /\ YiMr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower).
Theorem finish_arm_words start s lower sel:mapped start ->reached QG.entry_call start driver s -> (forall a,reached driver s Ybo a ->YbF a log ->YGf a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo) -> (forall base len,sel base len ->24<=len) ->(forall base len,sel base len ->owns base len) ->mapped s ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n bo -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbX bs tx log bo arr floor -> (forall a,YdU L s a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) ->covered_finish_inputs start s lower sel ->finish_body_words s lower sel ->forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Yfw dir(w2n bo) (w2n tx)sel a ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo a Ygg ep ->evaluate(Ygg,ep)=(None,b) ->forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YC base len p ->memory b p=memory ep p.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Input Body a b At Done E Cut Origin(Ga&Sa)Live Read ep Epi Kind Path Arm base len p Pick LowBase High Cell.
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:YdU L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Storage a Here)as(frames&Head).
pose proof(Y7B _ _ _ _ _ Read)as Keep.
destruct(YiNZ a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:Yke a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low(Floor tab R))]. }
exact(YiNg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi(YiNm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K)) (YiNo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia)Here(conj Ga Sa)ep Epi Kind Arm Ge Read)as((pre&_&_&_&Same&Bank&Seed) &Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max;unfold YC in Cell;lia. }
refine(YiNE ep b p lower(YI _ _ _ _ Epi Ma)ltac:(lia)Arm ltac:(lia)_).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(Ygz ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(proj1 Ge))|exact(Ycc ep en Entry(proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers&Stack).
split;[|exact Stack].
pose proof(Yi0f start pre a ep en bs tx msg fence first(proj1 Ma)Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
refine(YiXY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p(path_mapped _ _ _ _ Ma ToEn) (YrR _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:YiXZ ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygg).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(YiXi bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(YiXj bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YI _ _ _ _ Epi Ma)Bounds Seed0(YfeV ep site call eq_refl(@YiXu F ep ev q site args(YI _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:YbF a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi0Z a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo Ygg ep Path(Publish a At Names))as All.
refine(YiXe bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ep en lower base len p M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Path)) (YI _ _ _ _ Epi Ma)HereEn(YrR _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames ltac:(pose proof Bounds as(_&JB&_);assert(88<=QaE.YP)by(vm_compute;discriminate);lia) (Sizes base len Pick)High Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(Yaa _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(YiXv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y args body ls rt o p Mx(Cover _ _(or_intror(conj eq_refl eq_refl)))Room ltac:(unfold YC in Cell;lia) (YrR _ _ _ _ _(reached_trans _ _ _ _ _ _ ToEn Reach)Empty)Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+exact(YiXw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y args body ls rt o base len p Mx(Incl base len Pick)Cell Below Enter Eval End Other Reg).
+destruct(Body a b At Done E Cut Here(conj Ga Sa)ep Epi Kind Path Arm Ge en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success&Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
*exact(Creation base len p Pick LowBase High Cell site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
*exact(YiXy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y args body ls rt o p Mx ltac:(unfold YC in Cell;lia)Enter Eval End Other Reg).
Qed.
End Driver.
End Qctg.
Module Qcth.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaC QfJ Qui QXd Qas Qdv Qcu FrameIterationWork Qa4 QaR QQ QaH Qac Qb5 QJ Qab QcSO QcWd QcWl Qlr Qnt QhP Qha QfY Qf1 QcB QY QN Qat Qco.
Import QcWs QcWt QG Qan.
Import Q63 Qao QaV Qb3 QaQ Qbs QT QcWr Q7m QcWu QctO QctR Qctg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Local Abbreviation Ykw:=(Q7m.Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Local Abbreviation YrE:=Q7m.YrE.
Definition history_setter_heap(u v:state 64 HostMemory.HostMemory):=Ycb u v bs tx msg fence first/\ forall more,Y7 u bs tx msg fence first more ->forall b l watch,more b l ->w2n bo<=w2n b ->YC b l watch ->memory v watch=memory u watch.
Lemma history_finish_from_creation start s lower sel:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver s ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YbX bs tx log bo arr floor -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) -> (forall x,live_history L s x ->Yan Yar x=true ->lower+1<=clock x ->YhT start s bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L s x ->Yan Yar x=true ->lower+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall b len,sel b len ->owns b len) -> (forall a,YdU L s a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall en,reached driver s Qcu.finish_body en ->YbF en log ->forall base len p,sel base len ->w2n bo<=w2n base ->w2n base+len<=w2n tx ->YC base len p ->YZR Qcu.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) -> (forall en,reached driver s Qcu.finish_body en ->YbF en log ->Ykw en lower history_setter_heap) -> (forall en,reached driver s Qcu.finish_body en ->YbF en log ->Ykw en lower YrE) ->finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel.
Proof.
intros M0 Addr Root Sponge Floor Arr M Owned Room Geo Cover Heads Storage Incl Stored Words Heap Cells a b At Done E Cut Origin Ga ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow Time Gn Frames.
split.
2:{ intros base len p Sel Low Top Cell.
refine(YiYi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _ Path Here))Owned Room _ _).
2:{ refine(history_set_code_word start en lower Qcu.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p M0 Addr(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Here)))Sponge Floor Arr _ _ _ _).
- destruct Geo as(GA&GB&_);destruct Cell;lia.
- exists base,len;exact(conj(Incl base len Sel)Cell).
- intros q size[Reg|[-> ->]];[exact(Cover q size Reg)|exact Owned].
- intros wide Sub.
assert(At0:YdU L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
destruct(Stored a At0)as(frames&Head).
assert(Names:YbF a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ M At)as Ma.
refine(history_code_updates Qcu.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p(path_mapped _ _ _ _ Ma Hit)_ Geo(YmB Ybo a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)ltac:(split;reflexivity)Room base len(Sub _ _(Incl base len Sel))Low Cell _).
+intros q size[Reg|[-> ->]];apply Sub;[exact(Cover q size Reg)|exact Owned].
+intros more Next.
exact(Words en(reached_trans _ _ _ _ _ _ At Hit) (YmB Ybo a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)base len p Sel Low Top Cell more(fun b n O=>Next b n(Sub b n O))). }
pose proof(proj1(proj1 Gn))as(hp&os&fs&ws0&_&_&_&_&Tx&Fence&_).
destruct Cell;lia. }
destruct Origin as(x&Pr&On&Low&Same&Hist).
destruct(Heads x Hist On ltac:(lia))as((Bank&_) &Packet&_).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-Same;exact Ma).
pose proof(Ycc a x(eq_sym Same) (proj2(proj1 Ga)))as Links.
assert(High:YkQ x en).
{ destruct Bank as(ev&rec&tail&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(A&C&_).
pose proof(Storage x Hist On ltac:(lia)ev rec tail(conj A(conj C Spill)))as Head.
destruct(YiNZ a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Geo(proj2(proj1 Ga)) (Ygs _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)Epi)as(_&Protected&_).
exact(Ypz x a en(Ynr x a Same) (Ypz a ep en Protected(Ynr ep en Entry))). }
destruct(Y0F start x ep en Bank Kind Entry High)as(child&rec&parent&prev&kind&pm&rest&Chain&_).
pose proof(Storage x Hist On ltac:(lia)child rec _ Chain)as Head.
refine(YiYP start x a ep en z child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r Frames(proj2 Gn)Mx Bank Chain Packet Links Geo Head Same Epi Entry(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ Path Here)) (proj1(proj1 Gn))Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Hit.
pose proof(path_mapped _ _ _ _ Ma Hit)as Me.
assert(Gu:G u).
{ refine(conj(Yhr en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Me(proj1 Gn)Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
assert(Names:YbF a log).
{ pose proof(Ygs _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)as H.
destruct H as(_&_&_&_&_&_&_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
destruct(Heap en(reached_trans _ _ _ _ _ _ At Hit) (YmB Ybo a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move&Keep).
pose proof(Cells en(reached_trans _ _ _ _ _ _ At Hit) (YmB Ybo a _ en log(proj1 Ma)ltac:(split;reflexivity)Hit Names)u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->Y3G u w).
{ intros w Bound.
destruct Bank as(ev&slot&tail&root&stack&Ex&_).
destruct(proj1 Ex)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&_).
destruct Cursor as(sp&Ptr&Limit0).
rewrite(proj1(proj2 High))in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as<-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O&R&Seg).
destruct(Seg p q I base size Rel)as(Held&Above).
refine(Keep O(Pass O R)base size w Held _ Cell).
destruct Geo as(_&_&Gap1&Tx&_).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.
End Driver.
End Qcth.
Module Qcti.
  Import QoJ QceX QceY Q7m Qnt Qjw Qrr QoV Qq8 QoQ Q77 QtQ QOc QcfM QcfL QcfK QcfC Qu8 QcXm QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBA QBv QqU Qnq.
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
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QaC Qas QT Qdv QjT Qan Qa4 QaG QaR QQ QaH Qai Qb5 QJ Q0Q Qlr Qha QiW QcO Qja QjB QcB QbS Qfv QN Qgu QG Qa3 Qay Qco Qya Q0B Qok QbU Qd3 QmB Qf1.
Import QVN FrameIterationWork.
Import Qccn Qcck Qccl Qccm Qau QkO Qccp QcfU QlH QYg QcWd QMD QcfZ Q7m QfY Qcdf QcWu Qat Qcu Qcdh Qcfc Qcfb Qcfk Qcfs Qcfz QJE QcY1 QoJ QoM QcYe Q73 QnI Qms QoI QnY QhP Qig QcZC Qsg QY Qah Qou Qaw Qab Qbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas Qdv Qan FrameIterationWork Qa4 QaG QaR QQ QaH Qai Qb5 QqQ QmB QhP QoF Qrb Qja QjB QcB QN Qgu QG Qay Qco.
Import Qqn QpG QoQ QBD QpV Qha Qbz Qa3 QbS QfY QcTn Qp1 QJ Qr3 QcO Q0Q Qlr Qok QcSD QVN Q0B Qnt Qya Qd3 QiW QMD QbU Qcu Qsd QkO QoM QlH Qf1 QoJ.
Import BBCopy.
Import QY Qab QoV Qq3 Qou Qah Qhn Qbq QT QnY QoI QaE Qo1 Qrz Qjw Qig QrU QrS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7m QctR QctS QctT QctU QctV QctW QctX Qcta QctZ Qctb Qctc Qctd Qcte Qctf Qctg Qcth.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(YbE x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycr x.
Let selB:=fun b len=>sel b len \/(b=bo/\len=72).
Theorem YjMR input ctxt s0 k(head:state 64 HostMemory.HostMemory)cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start cut ->YA QG.entry_call start cut ->YbR start cut ->reached QG.entry_call start driver head ->Yif start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor ->YjB head msg owns -> (forall ev,YF head ev ->Ybn head ev 16=0) ->mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ybd start pl ->YgO start driver head -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->Yf5 selB head -> (forall p len,sel p len ->owns p len) -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->YkO head cut Live -> (forall x,live_history Live head x ->Yan Yar x=true ->cut+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall x,live_history Live head x ->Yan Yar x=true ->cut+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,YdU Live head a cut ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yf5 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdU Live head a(cut+1) ->Yf5 sel a) ->QcWd.covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut sel ->Yfw dir(w2n arr+128) (w2n tx)sel head -> (forall x,live_history Live head x ->Yan Yar x=true ->cut+1<=clock x ->Yfw dir(w2n arr+128) (w2n tx)sel x) ->forall x,live_history Live head x ->Yan Yar x=true ->cut<clock x ->forall p,YC bo 72 p ->memory x p=memory head p.
Proof.
intros D start Uc Pc Sc Site Digit Sponge Low Floor Sub KeyBo Geo Query Empty Mhead Own Room Nib Origin SubR ClearHead Incl Sizes Fuel Heads Every Stored ClearCache LocalFinish Selected ReadsAt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof Geo as(GA&GB&GC&GD&GE).
assert(J88:88<=QaE.YP)by(vm_compute;discriminate).
assert(PL:w2n pl<=w2n arr+128)by lia.
assert(Bound:w2n(YD bs)+64<=w2n arr+128)by lia.
assert(PlBo:w2n pl<=w2n bo)by lia.
assert(SpBo:w2n YG<=w2n bo)by lia.
assert(BoFloor:w2n bo<=floor)by lia.
destruct(Ycm _ _ _ Uc Pc)as(Uplus&Pplus).
assert(OwnBo:owns bo 72)by(apply Sub;left;left;right;right;right;left;left;right;left;auto).
assert(InclB:forall p len,selB p len ->owns p len)by(intros p len[H|[-> ->]];[exact(Incl p len H)|exact OwnBo]).
assert(SizesB:forall p len,selB p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx)by(intros p len[H|[-> ->]];[exact(Sizes p len H)|lia]).
assert(Wide:forall x:state 64 HostMemory.HostMemory,Yfw dir(w2n arr+128) (w2n tx)sel x ->Yfw dir(w2n bo) (w2n tx)selB x).
{ intros x(hp&ps&rs&zs&ix&H&F&C);exists hp,ps,rs,zs,ix.
refine(conj H(conj F _));intros b len Q;destruct(C b len Q)as(A&B&E);split;[now left|split;[lia|exact E]]. }
assert(FinishB:covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut selB).
{ intros a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _.
refine(LocalFinish a b Hit Done E Cost OriginA LiveA ep Epi Kind Arm Ge _).
destruct OriginA as(pre&Past&On&Tick&Same&Hist).
exact(YoC _ _ _ _ pre a Same(ReadsAt pre Hist On Tick)). }
assert(HeapWords:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Q7m.Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut(Qcth.history_setter_heap bs bo tx msg fence first)).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(history_publication_heap input ctxt s0 k cut Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR KeyBo Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(HighWords:forall en,reached driver head Qcu.finish_body en ->YbF en log ->Q7m.Ykw bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns en cut Q7m.YrE).
{ intros en Here Names x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY(Rx&Lx).
refine(YZS input ctxt s0 k cut Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room x y hashPtr len rv AtX Tgt HashCode HashLen Small HashRange Exec CutY Rx Lx).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
assert(PublishSites:forall a,reached driver head Ybo a ->YbF a log ->YGf a cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns Ybo).
{ intros a Here Names.
refine(YII input ctxt s0 k cut Ybo a bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_destruct_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uc Pc Site KeyBo Geo Query Sub Heads InclB(fun p len S=>proj2(SizesB p len S))Every(ClearCache selB ClearHead SizesB))as Destroy.
pose proof(history_creation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query KeyBo Heads InclB)as CreationWords.
pose proof(history_paid_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uplus Pplus Site Sc Geo Query KeyBo Heads InclB CreationWords)as PaidWords.
pose proof(history_quiet_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uc Pc Site KeyBo Heads InclB PaidWords)as LaunchWords.
pose proof(history_last_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB start head cut Site(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _))))))) (fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))LaunchWords Destroy)as Other.
assert(CodeWords:forall en,reached driver head Qcu.finish_body en ->YbF en log ->forall b len p,selB b len ->w2n bo<=w2n b ->w2n b+len<=w2n tx ->YC b len p ->YZR Qcu.finish_body en cut bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns p).
{ intros en Here Names b len p Pick L H Cell0.
refine(history_update_accounts input ctxt s0 k cut Qcu.finish_body en bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns D Uc Pc Nib Sponge Low PL Floor SubR KeyBo Geo Names _ _(reached_trans _ _ _ _ _ _ Site Here)Room b len p(InclB b len Pick)Cell0 L).
- split;reflexivity.
- destruct Origin as(o&Reach&Driver);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Driver Here)). }
pose proof(history_finish_from_creation bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut selB M(Qaw.Yac _ _ _ D)Site ltac:(lia)ltac:(lia)ltac:(lia)Mhead Own Room Geo Sub Heads Every InclB Stored CodeWords HeapWords HighWords)as BodyWords.
pose proof(finish_arm_words bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns start head cut selB M Site PublishSites(fun p len S=>proj1(proj2(SizesB p len S)))InclB Mhead Room KeyBo SubR Geo Stored FinishB BodyWords)as ArmWords.
pose proof(history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D InclB Site KeyBo Geo Heads(history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uc Pc InclB Site KeyBo Geo(N.le_trans _ _ _ Sponge Low)Query Empty Heads(history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D Uc Pc Site KeyBo Geo Query Sub(proj1 M)Fuel(proj1(proj2(proj2(proj2(proj2(Sc cut(N.le_refl _)))))))Heads InclB(fun p len S=>proj2(SizesB p len S))Stored(ClearCache selB ClearHead SizesB) (conj ArmWords Other))))as Mutations.
pose proof(history_memory_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D M Uc Pc Site SpBo BoFloor Fuel Heads Mutations)as Writers.
pose proof(history_reads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB input ctxt s0 k head cut D M Site Digit PlBo KeyBo Geo Writers)as Reads.
intros x Past On Time p Cell.
exact(history_observed_prefix bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns selB head cut Mhead Reads(Wide head Selected)x Past On Time bo 72(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)p Cell).
Qed.
End Head.
End Qcti.
Module Qctj.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfJ QU QaF FrameIterationWork QQ QaH Qac Qb5 QJ QcB Qkq QN Qae Qbs Qco.
Import Qbq Qb6 QaR Qa4 QbT Qkr QaB Qcn Qaf Qab Qad Qao Qha Qlr Qcm Qfh Qo0 Qat Qa8 QlT QdB Qau Qb2 QkO Qtr QcTK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 F=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YC b len a ->memory y a=memory x a).
Lemma older_read_keep(x y:state 64 F)hp:L x ->Limit x ->Yn x hp ->w2n hp<=w2n Yy -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h&parts&records&zones&index&Ptr&Frozen&Span).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top&_&_&_&P&_&_&BB&T&Fm&M&End&_).
unfold Yn in P;rewrite H in P;injection P as<-.
intros b len(_&_&Stop)a[Lo Hi];apply Words;lia.
Qed.
Definition history_read_sites(s:state 64 F)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Lemma read_keep_same(x y a b:state 64 F):Yj a=Yj x ->Yj b=Yj y ->Keep a b ->Keep x y.
Proof.
intros E D(hp&parts&records&zones&index&H&Max& (h&Dir&Reads&Name&Ready) &Words).
exists hp,parts,records,zones,index.
split;[change(Yn(Yj x)hp);now rewrite<-E|split;[exact Max|split]].
- exists h;split;[exact(YuU a x h dir parts records zones(eq_sym E)Dir)|].
change(Y7p(Yj x)h dir parts records zones(w2n tx) /\ FLOOKUP(globals(Yj x))(Yag false)=Some(ValWord(Yq index)) /\ YaD(Yj x)h index).
rewrite<-E;auto.
- intros base len Piece addr In.
change(memory(Yj y)addr=memory(Yj x)addr);rewrite<-E,<-D.
exact(Words base len Piece addr In).
Qed.
Definition history_observed_step(s:state 64 F)lower:=forall x y,Qbq.driver_prefix s x ->live_history L s x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.
Theorem history_observed_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish&Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yj y0=Yj x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Ygz x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y0 E W). }
assert(Lf:forall x y0,Yj y0=Yj x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya7(Yj y0)ev rec);now rewrite E]]]]. }
destruct(Yfe _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Ycl s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiQf driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdU L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcU(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin(Lf pre mid Frame Old) (Lf(YcU(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (YoC dir(w2n bo) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybj(YaX(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YT9 a out Body)as(op&Fetch).
assert(Origin:YdU L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(Yks(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(Yfd a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YGU a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(YoC dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YxS L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(Yks(dec_clock pre)out pc)out eq_refl Next) (YoC dir(w2n bo) (w2n tx)sel pre a eq_refl Bound)).
Qed.
Theorem history_observed_prefix(s:state 64 F)lower:mapped s ->history_read_sites s lower -> (forall x,live_history L s x ->Yan Yar x=true ->lower+1<=clock x ->Limit x) ->forall x,live_history L s x ->Yan Yar x=true ->lower<clock x ->forall b len,sel b len ->w2n lo<=w2n b ->w2n b+len<=w2n bs ->forall p,YC b len p ->memory x p=memory s p.
Proof.
intros M Sites Bounds x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(Bounds a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End Qctj.
Module Qctk.
  Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import QT Qag Qa7 Qbp QQ Qaf QJ QN Qby5 QaVG Qke Qbg QaxM QYJ QBe Qaw QG Qah Qbyw QaF QlC QaW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YjMS input ctxt s0 k s kb a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->YNI start a ->w2n kb+128<=w2n a.
Proof.
intros D start Site Key Early.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Reach)as Cs.
destruct(Ya5 _ _ _ _ Reach)as[(Wrong&_)|(q&en&Edge&Tail)];[discriminate Wrong|].
assert(Path:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
pose proof(Yac guestAst _ s0 D)as Base.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YciR HostMemory _ start _ st _ M Path Tail eq_refl)as(d&c&At&Run&Suffix).
destruct(YhJV start d Yga M Base eq_refl At)as(Reach0&Visit&kb0&hdr&hp&First&_).
pose proof(YJ _ _(proj1 M)_ _ Reach0)as C0.
pose proof(YJ _ _(proj1 M)_ _ At)as CodeD.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)CodeD)as Cc.
pose proof(proj1(proj2(proj2 evm_startup_checks)))as Stay.
change(FLOOKUP(globals s)Yeu=Some(ValWord kb))in Key.
rewrite(proj2(Yai _ _ Stay YeH _ _ s Cs eq_refl From))in Key.
rewrite(proj2(Yai _ _ Stay YnX _ _ _ Cc eq_refl Suffix))in Key.
rewrite(Yap _ _ Stay(Yga,d)CodeD eq_refl _ _ Run)in Key.
change(FLOOKUP(globals d)Yeu=Some(ValWord kb))in Key.
rewrite(proj2(Yai _ _ Stay YFh _ _ _ C0(proj1(proj2(proj2(proj2 evm_startup_checks))))Visit))in Key.
exact(Early kb Key).
Qed.
End Qctk.
Module Qctl.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QU QaF FrameIterationWork QQ QaH Qac Qb5 QJ QcB QN Qae Qbs Qco.
Import Qbq QaR Qa4 QY Qab Qad Qao Qha Qlr Qfh Qat Qa8 QdB Qau.
Import SourceSemantics.
Import HostMemory.
Import Qcck Qdv Q0J QbVc QbVh Qgw QG Qag Qa7 Qayy Qzm Qay Qby QbEC Qgr QkO Qtr.
Import QrY QcqC Qctk Qzy Qctj.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 F=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YC b len a ->memory y a=memory x a).
Lemma band_read_keep(x y:state 64 F):L x ->Limit x ->w2n bo<=floor -> (forall a,w2n lo<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp&parts&records&zones&index&H&Frozen&Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h&os&fs&ws0&Ptr&_&Max&_).
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_&Base&End);apply Words;lia.
Qed.
End Driver.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->YH7(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Theorem history_reads_from_writers input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->Ydk start lo ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor ->history_writer_sites s lower ->history_read_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Spot KeyEnd(Bl&End&Gap&Arr&Floor) (Fin&Writers).
pose proof(proj2(proj2(proj2 Spot)))as Digit.
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&TsG&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Yk3 op))as[Ar|Ar].
{ destruct(YgJw input ctxt s0 k a b op lo D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgJm start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi;apply W;[left|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgBF a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YLM input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk1 input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y9d input ctxt s0 k a b ev rec kb(YD bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound ltac:(lia)_).
intros x Lo Hi.
pose proof(low_spot_up start lo x Spot Lo)as SpotX.
pose proof(YjMS input ctxt s0 k a kb x D Site Key(proj1(proj2(proj2 SpotX))))as KeyX.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs TsG BL ltac:(change(w2n Yy)with scratchStart;lia))as(KeyAway&_).
apply W;[unfold YUZ;lia|lia].
Qed.
End History.
End Qctl.
Module Qctm.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QU QaF FrameIterationWork QQ QaH Qac Qb5 QJ QcB QN Qae Qbs Qco.
Import Qbq QaR Qa4 QY Qab Qad Qao Qha Qlr Qcm Qfh Qat Qa8 QdB Qau.
Import SourceSemantics.
Import HostMemory.
Import Qcck Q0J Qgw QG.
Import Qccl QcSE Qgx QeO QmB BBCopy QhP Qai Qan Qgk.
Import Qd0 QcL2 QcL3 QbOZ QbB4 QbN QbW Qaw Qbz QbE Qar Qci QkO Qtr.
Import Qctj Qctl.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_mutation_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
  Theorem history_memory_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n lo ->w2n bo<=floor ->YkO head lower L -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_mutation_sites head lower ->history_writer_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads(Finish&Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)YfS))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)Yn5))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) & ((_&Full) &Floors&_) &_).
assert(Chain:YaH pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YN7(Yj a)ev rec l)by(rewrite Eq;exact(YfzX pre ev rec tail l Fr Inv)).
pose proof(Yi39 pre a ev msg rec l(f_equal(@memory 64 _)Eq) (Floors ev rec tail Chain ev rec(or_introl eq_refl))Logs)as After.
pose proof(proj1(YHu start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymi start pre Yb8 lower M(Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Ycl head pre Prefix))ltac:(lia))as A.
assert(Arena:YZ a)by(change(YZ(Yj a));now rewrite Eq).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Bf:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YHm a ev l hp(fun x=>w2n x+8<=w2n tx)).
{ change(YN7 a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi36 start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;apply W;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ynd a(w2n op)).
{ unfold Ynd.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YHu start a pre(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiMv input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(band_read_keep lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End Qctm.
Module Qctn.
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
Import QaC QZ QT Q8d QU Qaa QaE Qit QQ Qac QJ Qab Qb3M QmE QkY QsM Qb0R QaK QaQ QN Qat Qau QaT Qae QbC Qa0 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Definition packet_word {F}(s:state 64 F)bs tx msg fence first addr:=exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\w2n msg+176<=w2n b/\YC b len addr.
  Definition journal_word {F}(s:state 64 F)(bs tx log msg fence first addr:word 64):=exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\(w2n addr+8<=w2n bs/\w2n b+len<=w2n log) /\ YC b len addr.
Lemma packet_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YSV s t hp stop log ->journal_word s bs tx log msg fence first addr ->journal_word t bs tx log msg fence first addr/\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns&b&len&Rt&O&L&Cell).
pose proof(Yrm s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+exact(YXq s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h&_&_&_&H&_&_&_&Gap&Fm&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YC in Cell;apply W;[left;lia|].
destruct L;lia.
Qed.
Lemma packet_table_update {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:journal_word s bs tx log msg fence first addr ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->memory t addr=memory s addr.
Proof.
intros(owns&base&len&R&Own&Above&Cell)Member Field M T Body.
pose proof R as(hp&old&fresh&warm&Hp&_&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds).
destruct(Ybq s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready&Apart).
destruct(Bounds _ _ Own)as(Lo&Size&End).
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Yla s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End(proj1(YfK _ _)Apart _ _ Own)Cell).
- apply(YwH s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YC,YU in*;lia.
Qed.
Lemma packet_jset {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YEG root start s t hp log tab key value ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yn en stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp stop addr Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next&Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yl en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yl;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yj t)addr=memory s addr);rewrite End.
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.
Lemma packet_jdel {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(Yeau root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&Stop&Al&Span&Bs&Ts&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yj t)addr=memory s addr);rewrite End.
destruct(packet_journal_frame s en bs pl rows n bo arr tx log builder msg fence first hp top addr Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next&Keep).
exact(eq_trans(packet_table_update en last bs tx log msg fence first spec tab v addr Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field) (path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.
End Qctn.
Module Qcto.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import QaC QhV Qbw Qbc QaD Qb3 QbIQ QbFK Qey QT Q8d Qxv QbHz Qec FirstDirectRows QL7 Qv8 Qw5 QDD Qao QnJ QgY QaE QaU QQ Qa9 QfO Qax QxP QdK QIA Qko Qaq QJ Qab QcJw QaK QaQ QN Qat QyK SiteTracker Qay Qby QaT Qae QaA QanD Qad.
Import QCO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import Qctn.
Local Example journal_parameters:sget(Qko.params(strlit "jset"))(strlit "key")=Some One/\ sget(Qko.params(strlit "jset"))(strlit "value")=Some One/\ sget(Qko.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:Yj y=Yj x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya4 x y bs tx msg fence first Eq owns R)Rest).
Qed.
Theorem owner_jcall_packet {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:YeVY u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run Item.
destruct(YeVT u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QyK.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(Yha u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QL7.YeVV)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QL7.YeVW)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeVa e u q g args bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeY g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcN u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=forall u t g args ret,lreach YBq e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Lemma transient_packet_tail {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y5g _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.
Theorem transient_packet_word {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YBq,e)=(Some(panSem.Return ret),t) ->journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
destruct Item as(owns&base&len&Rt&O&High&Cell).
pose proof Rt as(hh&_&_&_&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(E:hh=h)by(unfold Yn in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n(YD bs) /\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YC in Cell;destruct Order;lia. }
assert(Past:w2n a+8<=w2n(YD bs))by exact(proj1 Off).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YBq Yh guestFn_set_transient_storage body]in Run.
destruct(Yxv YBq e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgY.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVZ)as ->.
destruct(YjT(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_introl Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&Be2&_).
pose proof(Yrm e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k).
assert(R2:Y7 x2 bs tx msg fence first wide).
{ refine(Yfee e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply QhV.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite<-Same.
destruct(Yfgj _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxv _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yeb _ _ _ _ _ _ _ _ Yez D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdX(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(YeTF _ _ _ _ E5)as(_&G5&_&Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoU in D.
injection D as<-;injection E as<-;apply YeKy;[lia|].
change(w2n h+8*4<dimword 64);rewrite YGa in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4' &_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:Y7 x5 bs tx msg fence first wide).
{ refine(YGk x2 x5 bs tx msg fence first h(Yab h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yn;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCL ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yah r ->journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeVi h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeY(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QyK.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YeVj)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(packet_word_frame y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
End Qcto.
Module Qctp.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QbFY QT QCF QDD Qaa Qao Qow QQ Qkm Qaq QJ QcJw QjN QN SiteTracker Qae.
Import QCO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import Qctn.
Theorem tstore_packet_entry {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCL ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns&base&len&R&Item&Floor&Cell).
pose proof(proj1 M)as C;pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YCL ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yo in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply YeE in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply Ygc in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeVf x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply Ygc in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeVf x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply YeE in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeVd x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply YmG in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeVh x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply YmG in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(YkU _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
refine(YfZV h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top&_&_&_&H&_&Cap&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YCL ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
Qed.
End Qctp.
Module Qctq.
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
Import Parameters.
Import QeU Qbc QtO QbNi QbIP QbIS QbIR QT Qh2 QdZ Qgz Qe0 QbW QKo QDD QJl QaF Qao QEJ Qah Qzy Qzm QaE QaU Qfs QrD QQ Qa9 Qbz QzB Qbd Qac QJ QgT Qaj QcJw QRh QRY QcRv QcRw QfM QaK QN Qat SiteTracker QG Qkj Qay Qby Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Import QrY Qctk Qctn Qcto Qctp.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem transient_packet_body {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCL ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->scratchStart<=w2n rec ->YaB h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r -> (w2n kb+32<=w2n bs/\w2n kb+32<=w2n addr) ->YmS ev rec addr ->cellP h ev rec addr(memory h addr) ->journal_word h bs tx log msg fence first addr ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros(Kgap&Kaddr)Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n kb+32<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YC in Cell;lia. }
destruct Bounds as(AfterMsg&LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y3g(Yh guestFn_op_tstore)h P Move YMi _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YMi in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAl f=true \/f=strlit "charge_gas").
{ unfold Yt5 in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yug;intros x b ls rt o z At Current En Body Flow.
exact(YDC _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Yxk guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGL;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YKQ x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(YZl z ev rec _ _ LowWord Stack(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(Yfgl h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YKQ x z ev rec Fr Gap(Yfgh x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(YZl z ev rec _ _ LowWord Stack(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem transient_packet_observe input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YaB s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ydk start addr ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Spot Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yh8 input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YjMS input ctxt s0 k s kb addr D Site Key(proj1(proj2(proj2 Spot))))as KeyA.
destruct(Yk1 input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcS s ev rec St)as Low.
assert(Cells:YmS ev rec addr/\Ye9 ev rec addr/\cellP s ev rec addr(memory s addr)).
{ apply YWE;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns&base&len& (top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold YC in Cell;lia. }
destruct Cells as(Clear&Hand&Live).
refine(YXx _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycs s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:YaB h ev rec)by exact(YeA s h ev rec(f_equal(@Yx _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
End Qctq.
Module Qctr.
  Import QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qd0 QfJ QeO Qgw Qas QU Qdv QbW QaF FrameIterationWork Qa4 QaR QaH Qbz Qb5 Qcn QJ Qab Qfh Qccm Qlr QhP Qha QcJw QcRx QcB Qkq QY QN Qat Qau QG Qay Qae Qco Qad.
Import QkO QeP Qtr.
Import QrY QcqC Qctn Qctq Qctm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YC b len a ->memory y a=memory x a).
Lemma history_journal_words a b:Y7 a bs tx msg fence first sel ->Limit a ->w2n bs<=w2n log -> (forall x,w2n lo<=w2n x ->w2n x+8<=w2n bs ->journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Frozen&_)End Words.
assert(Max:w2n hp<=w2n Yy).
{ pose proof Group as(h&_&_&_&Ptr&_&Max&_);unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact Max. }
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd&U);destruct Piece as(Piece&Lo&Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _(ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
split;lia.
Qed.
Definition history_table_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->Keep a b).
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->Ydk start lo ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_table_sites head lower ->history_mutation_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Spot Key(Bl&End&Gap&Arr&Floor)Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b(Yex a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound ltac:(lia)).
intros x LoX _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x D(reached_trans _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap(low_spot_up start lo x Spot LoX)Mode).
Qed.
End History.
End Qctr.
Module Qcts.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qgj QdE QU Qdv Qtc QfK FrameIterationWork QQ QJ Qfh QcX1 QkO Qf1 Qnp QN Qat Qau Qae Qco Qad.
Import QrY Qan.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YjMT {F}(start:state 64 F)(a:word 64):Ydk start a ->88<=w2n a.
Proof.
intros(Le&_);assert(Low88:88<=w2n(YG:word 64))by(vm_compute;discriminate);lia.
Qed.
Section Finish.
Context {F:Type}(lo bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words(a b:state 64 F)frames:88<=w2n lo ->mapped a ->Yaw a ->YbX bs tx log bo arr floor ->YfZ bs pl rows n bo arr tx log buf msg fence first a frames ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) -> (forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo a Ygg ep ->evaluate(Ygg,ep)=(None,b) ->forall base len p,sel base len ->w2n lo<=w2n base ->w2n base+len<=w2n bs ->YC base len p ->memory b p=memory ep p) -> (forall base len,sel base len ->24<=len) ->Yfw dir(w2n bo) (w2n tx)sel a ->exists hp parts records zones index,Yn a hp/\w2n hp<=w2n Yy/\ YrD a dir(w2n tx)parts records zones index/\ (forall base len,(sel base len/\w2n lo<=w2n base/\w2n base+len<=w2n bs) ->forall p,YC base len p ->memory b p=memory a p).
Proof.
intros LowPl M Links Bounds Storage Done Run Child Sizes(hp&parts&records&zones&index&H&Frozen&Span).
pose proof Storage as((ws&item&_&_&_&Tables) &_).
destruct(Yetv a b Done Run)as(ep&_&Epi&Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _(conj Frozen _))).
- destruct Tables as(h&_&_&_&Q&_&Max&_).
unfold Yn in Q;rewrite H in Q;injection Q as<-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick&Low&High).
transitivity(memory ep p).
+destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*now rewrite(YNY _ _ Root).
*exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+exact(YiZC a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Storage Epi base len ltac:(destruct Bounds as(BB&JB&JC&JD&_);assert(88<=QaE.YP)by(vm_compute;discriminate);lia) (Sizes base len Pick)ltac:(destruct Bounds as(BB&JB&JC&JD&_);assert(88<=QaE.YP)by(vm_compute;discriminate);lia)p Cell).
Qed.
End Finish.
End Qcts.
Module Qctt.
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
Import QdA Q3e QDt Qe0 QbW Qan QaF Qao QQM QEJ Qah Qgo Qfs Qsr QQ QbM Qbd Qac QxL QSp QXn Qai QJ Qaj Q1k QRh QRY QY QaQ QN Qat Qkl QZe QG Qad QrY Q6l.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_selfbalance_cell input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd7 a bs pl rows n bo arr tx log builder msg fence first ->YcC bs tx msg fence first a ev ->w2n YG<=w2n bs ->forall owns,Y7 a bs tx msg fence first owns ->forall addr,Ydk start addr ->w2n addr+8<=scratchStart -> (exists p len,owns p len/\YC p len addr) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcS a ev rec St)as Floor.
intros Sponge owns Tabs addr AddrLo Top Piece.
destruct(YWE a ev rec addr Fr Gap St Top)as(Clear&Hand&LiveCell).
refine(YXx Yz a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yx _)E)LiveCell)as I.
destruct(YfA bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygla Yz a h t ev cm target r(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q))) (fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y4f stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiBB h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y37 a h en ev(YOK a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFL ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YC3 h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Yxg bs tx msg fence first en target(Ymo bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YHx true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi44 en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfq en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya8 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YKd input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yt1 en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Yt1 en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Yt1 en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yt1 en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMB en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKQ en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
pose proof(Yi5g a en bs tx msg fence first owns Tabs Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
pose proof(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re addr(conj AddrLo Piece))as Kept.
exact(YZl z ev rec addr _ Top Stack(eq_trans Kept(proj2(proj2 Q)))).
Qed.
End Qctt.
Module Qctu.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qd0 QfJ QeO Qgw QdA Qas QZ QU Qdv QbW Qan QaF FrameIterationWork Qa4 QbN QaG QmH QaR QaH Qbz Qai Qb5 Qcn QJ Qab Qaj Qfh QkO Qccn Qcco Qlr QhP Qha QT1 Qki Qja QjB QcB Qkq QY QN Qat Qau QG Qa3 Qay Qae Qco Qad.
Import Qtr.
Import QrY QcqC Qctt Qctr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(lo bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>Yfw dir(w2n bo) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n lo<=w2n b/\w2n b+len<=w2n bs) ->forall a,YC b len a ->memory y a=memory x a).
Definition history_after_self(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->Keep a b).
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->Ydk start lo ->w2n(YD bs)+64<=w2n bo ->YbX bs tx log bo arr floor ->w2n YG<=w2n bs ->YjB head msg owns -> (forall ev,YF head ev ->Ybn head ev 16=0) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_after_self head lower ->history_table_sites lo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Spot Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16).
{ intros ev Active;destruct(Yeqx a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybn a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybn,Yl in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_& [Targets _] &Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(YvB a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail Targets Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof(low_spot_up start lo addr Spot ltac:(destruct WordIn;lia))as SpotA.
assert(SpotB:w2n addr+8<=w2n bs)by(destruct WordIn;lia).
pose proof WordIn as(Low&High);change(w2n Yy)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P(reached_trans _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(YfA bs tx msg fence first pre a ev Eq Target)Sponge owns R addr SpotA ltac:(lia)_).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End Qctu.
