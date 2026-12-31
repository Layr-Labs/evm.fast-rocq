From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0039 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0040 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0002 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0047 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0044 ProofBatch0049 ProofBatch0088 ProofBatch0054 ProofBatch0087 ProofBatch0126 ProofBatch0127 ProofBatch0102 ProofBatch0097 ProofBatch0093 ProofBatch0100 ProofBatch0103 ProofBatch0094 ProofBatch0089 ProofBatch0077 ProofBatch0055 ProofBatch0124 ProofBatch0125 ProofBatch0062 ProofBatch0076 ProofBatch0085 ProofBatch0095 ProofBatch0057 ProofBatch0080 ProofBatch0101 ProofBatch0072 ProofBatch0056 ProofBatch0065 ProofBatch0110 ProofBatch0090 ProofBatch0104 ProofBatch0073 ProofBatch0063 ProofBatch0069 ProofBatch0026 ProofBatch0082 ProofBatch0092 ProofBatch0014 ProofBatch0067 ProofBatch0058 ProofBatch0022 ProofBatch0004 ProofBatch0123 ProofBatch0120 ProofBatch0121 ProofBatch0091 ProofBatch0081 ProofBatch0118 ProofBatch0078 ProofBatch0074 ProofBatch0108 ProofBatch0083 ProofBatch0059 ProofBatch0075 ProofBatch0045 ProofBatch0114 ProofBatch0086 ProofBatch0019 ProofBatch0084 ProofBatch0010 ProofBatch0043 ProofBatch0071 ProofBatch0028 ProofBatch0106 ProofBatch0066 ProofBatch0098 ProofBatch0116 ProofBatch0020 ProofBatch0068 ProofBatch0070 ProofBatch0041 ProofBatch0105 ProofBatch0051 ProofBatch0060 ProofBatch0109 ProofBatch0115 ProofBatch0079 ProofBatch0005 ProofBatch0061 ProofBatch0050 ProofBatch0117 ProofBatch0119 ProofBatch0111 ProofBatch0112.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
Module QcWM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QY QaW Qgy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qan Qdh QcH QaW QuP Qgy Qbg QnX.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import QcY Qks Qjb QlU QcH Qan.
Local Definition YiXE(p:prog 64):bool:=match p with|DecCall k _ f _(Seq(panLang.Call _ name _) (DecCall eq _ cmp _ _))=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256" /\eq=strlit "eq" /\cmp=strlit "memeq") |_=>false end.
Definition before_deposit:=outside_names(map strlit["create_finish";"depth0_prepare";"execute_block";"finish_child";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_code";"set_delegation"]).
Example deposit_after_init_checked:forallb(cut_entry Yea YiXE before_deposit)(functions guestAst)=true/\ Yfu Yea YiXE before_deposit QG.entry_call=true/\ Yfu Yea YiXE before_deposit(Yh guestFn_set_code)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YiXF input ctxt s0 k root sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yfu Yea YiXE before_deposit root=false ->reached QG.entry_call start root sys ->reached root sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaG=Some(ValWord ptr) /\w2n ptr+64<=w2n bs/\w2n YG<=w2n bs.
Proof.
intros D start Bad Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct deposit_after_init_checked as(Closed&Safe&_).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcvU input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
destruct(YcTf input ctxt s0 k st D Visit)as(hp&H&Hi&owner&tab&B' &Slot&Floor&_);rewrite B in B';injection B' as<-.
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.
Theorem YiXG input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_set_code)sys ->reached(Yh guestFn_set_code)sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaG=Some(ValWord ptr) /\w2n ptr+64<=w2n bs/\w2n YG<=w2n bs.
Proof.
intros D start;exact(YiXF input ctxt s0 k _ sys p u D(proj2(proj2 deposit_after_init_checked))).
Qed.
End QcWM.
Module QcWN.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBJ Qez QT Qag QaW Qa7 Qcg Qbg Qdh Qaf QJ QY QN QG Qay Qby.
Open Scope N_scope.
Local Opaque evaluate.
Import QcWM.
Theorem YiXH input ctxt s0 k en p u bs tx log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_set_code)en ->reached(Yh guestFn_set_code)en p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) /\w2n(YD bs)+64<=w2n log.
Proof.
intros D start Root Local Bs Ts Journal Pos;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct deposit_after_init_checked as(Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good Bad Root)as(q&st&Q&At&Path).
pose proof(Yc3 Yea _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(YA3 input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(j&Lo&Hi&J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YJ _ _ C _ _ At)as Cs.
destruct journal_globals_fixed as((JStable&JK) &_).
rewrite(proj2(Yai _ _ JK _ _ _ _ Cs JStable Full)),J in Journal;injection Journal as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End QcWN.
Module QcWO.
Import QcVJ Qc0 QDr.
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
Import QgL Qbkz QAS Qyu QdA Q1A QE4 Qas QT QEd QU Qdv QaE QQ Qa9 Qac QJ QT1 QcQG Qfp QaK QN Qat Qdf QG Qay Qco Qlf QjE Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiXI(boot u last:S)bs pl rows n bo arr tx log buf msg fence first ca v ws kb sel:let builder:=BuilderKeyBuffer buf in mapped boot ->reached QG.entry_call boot(Yh guestFn_modify_state_commit)u ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yam u bs pl rows n bo arr tx log builder msg fence first ->Yaw u ->YbF u log ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord(YD bs)) ->Ya u(strlit "addr")ca ->Ycj u bs tx msg fence first ca ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) ->Y4o bs tx msg fence first u last ->Yda cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yda cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qc0.account_snapshot u last bs tx.
Proof.
intros builder Map Path Order High After R Links(Ju&Cap)Buf A Created Body(_&_&Move&_)Bu.
pose proof(YvB u bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(F&Fields&_).
assert(New:Ybu u bs pl rows n bo arr tx log builder msg fence first)by(exact(conj R(conj(proj2(proj2 Ix))(conj F Fields)))).
assert(Ku:Yct bs tx msg fence first u ca)by(now right).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(Gap:YrN log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiUk bs pl rows n bo arr tx log buf address msg fence first(Yq1 tx cacheTag)boot u last v ca inner ws item kb Map Path Base Span Gap Order High After New Buf Rows Cache A(YFG _ _ _ _ _ _ _ Ku)Body)as(Snap&Rend&Cend).
split;[split;[exact(Move sel RT)|]|exact Snap].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhn u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(ReadTx:Yos tx ca \/Ycj u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
destruct New as(Rm&Idx&Floors&All).
destruct(Ygxp u last bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ Map Path)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)as(_&_&_&_&_&_&Early).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End QcWO.
Module QcWP.
Import QcTu Qb3M QaQ.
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
Import QaC Qas QZ QT QU Qaa QaE QQ Qac QJ QcTX Qc0 QkY QaK QN Qat QG QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiXJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Yl s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YEG(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:Y7 en bs tx msg fence first owns).
{ refine(YXq s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yl en tx 48=Word tab).
{ unfold Yl;rewrite Jf;[exact Slot|left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ycg s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yd5 en fin t bs tx Ft _).
refine(YiRZ en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 48 32 32 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
left;exists key,value;auto.
Qed.
Import QcVJ Qc0.
Import SourceSemantics SourceAllocation Parameters.
Import HostMemory.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qcw QAS Qbj8 QbjG Qyu QYk QE4 Qas QZ QT QU Qdv QaE QQ Qac QJ QcQP QcQG QaK Qaxz QaQ QN Qat QG QaT Qco Qlf QjE Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate Yi guestAst.
Lemma YiXK(start origin s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first tab key value ret ws kb X:let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start(Yh guestFn_jset)s ->Yam origin bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->Ygpn origin s bs tx msg fence first key -> (forall a,YcM key 32 a ->YC key 32 a) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbF s log ->Yl s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yda cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Y4o bs tx msg fence first s t/\Yda cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qc0.account_snapshot s t bs tx.
Proof.
intros builder M At Orig Links Hash Q Before After Names Slot T K V Run(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
pose proof(YiJ7 origin s t bs pl rows n bo arr tx log builder msg fence first tab key value ret(path_mapped _ _ _ _ M At)Orig Links Hash Q Before After Names Slot T K V Run)as E.
split;[exact E|].
split;[split;[exact(proj1(proj2(proj2 E))X RT)|]|].
2:{ pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
exact(YiXJ s t bs pl rows n bo arr tx log builder msg fence first tab key value ret(path_mapped _ _ _ _ M At)R Before After(proj1 Names) (proj2 Names)Slot T K V Run). }
assert(Gap:YrN log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Ylq s ws bs item(proj1 Cache)Placed)as(Base&Span).
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key/\len=32)).
assert(Rs:Y7 s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_&Tx&_).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
destruct(YES _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 48 32 32 8)tab ltac:(cbn;auto 10)Slot)as Bound.
destruct(Ygsb start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yq1 tx cacheTag)inner ws item kb M Before ltac:(lia)After T K V ltac:(cbn;tauto) (conj Dom Slot)Rows Base Span Cache Gap At Run ltac:(lia))as(Rend&Cend&Keep).
{ intros hp r H A Tr;right.
pose proof(Ygq4 s bs tx msg fence first owns tab hp r key Rs(or_intror(conj eq_refl eq_refl))Q Slot H A Tr)as K0.
exact(proj2(Yf0u s tab key hp r(Yf0v s tab key K0)H A(proj1 Tr))). }
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a Low High;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
- lia.
Qed.
End TrackCache.
End QcWP.
Module QcWQ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.
Import QT Qag QaW Qa7 Qno QcWM Qbg Qd1 QcY Qaf QJ QY Qks QN QG Qjb.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem YiXL input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_set_code)sys ->reached(Yh guestFn_set_code)sys p u ->FLOOKUP(globals u)YaG=FLOOKUP(globals(YcJ start))YaG.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct deposit_after_init_checked as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _ C _ _ Visit)Stable Route)).
exact(Y5L input ctxt s0 k st D Visit).
Qed.
End QcWQ.
Module QcWR.
Import QRG QcVJ Qc0.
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
Import QgL Qas QT QU Qan Qah QaE QQ Qai QJ QbX QRZ QT1 QsV QcWQ QcQG QY QaK QN QG Qay Qco Qlf QjE Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate Yi guestAst.
Lemma YiXM input ctxt s0 k lower sys en t target rv bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let root:=Yh guestFn_set_code in reached QG.entry_call start root sys ->reached root sys(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya6 start ws ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yaw en ->Ya en(strlit "addr")target ->Ycj en bs tx msg fence first target ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yda cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->Y4o bs tx msg fence first en t/\Yda cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qc0.account_snapshot en t bs tx.
Proof.
intros D start builder root Sys Hit U P Floor Gap BL LT Work R Links Key New Run Time Seed.
pose proof(YiJ3 input ctxt s0 k lower lower D U P(N.le_refl _)en t target rv bs pl rows n bo arr tx log builder msg fence first(QY.reached_trans _ _ _ _ _ _ Sys Hit)Floor Gap R Links Key(or_intror New)Run Time)as E.
split;[exact E|].
destruct Seed as(Rx&item&address&L&Place&Gaps&Loc&High&Rows&Saved).
pose proof(YvB en bs pl rows n bo arr tx log builder msg fence first R Links Gap)as Ix.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
destruct(YiRU input ctxt s0 k lower root sys en t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yq1 tx cacheTag)L target rv ws item kb D(fun p u=>YiXL input ctxt s0 k sys p u D Sys)Map Sys Hit U P(conj Place Rows)BL LT Floor Work(or_intror(YlY en bs tx msg fence first target New(proj2(proj2 Ix))))Key Run Time)as(Post&Next).
split;[split;[exact(proj1(proj2(proj2 E))X Rx)|]|].
2:{ exact(Y1E input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Sys Hit)U P Run Time Floor R target(or_intror(YlY en bs tx msg fence first target New(proj2(proj2 Ix))))Key). }
exists item,address,L;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Saved))))).
Qed.
End TrackCache.
End QcWR.
Module QcWS.
Import Qss Qc0.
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
Import QaC Qcw Qjo QLN QbjP Qbj8 Qc0Z Qhc Qyu Qui QeP QbgJ Qas QT QU QlD Qv8 QaE Qcr Qlb QeG QQ Qac QoN QJ Qab QyO QbN2 QvW QaK QN Qat QJi Qae Qco Qad Qlf QjE Qau QcD.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate Yi guestAst.
Lemma YiXN {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:w2n ws<=w2n bs ->Ych x ws bs ->YbS x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yn x hp ->Yn y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Ych y ws bs/\YbS y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros LowWs P C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h&H0&_&_&Low&Ready) &Apart&KeyBuf&top&old&fresh&warm&Layout&Sep).
pose proof Layout as(Ht&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H,H0,Ht;rewrite H in H0,Ht;injection H0 as<-;injection Ht as<-.
split.
- apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first C P);intros;apply Keep;lia.
- split.
+exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(YiZ x y hp stop ws item Ready(proj1 Bounds) (Keys(strlit "ws")ltac:(discriminate))D B _).
intros base len a R W;apply Keep.
{ unfold YC in W;destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Earlier&Tree).
pose proof(Yt3 x hp item Tree base len Seg);lia. }
pose proof(YlI x hp ws item Low Ready base len R);unfold YC in W;lia.
+split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(YrW x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout Ptr Al Bounds(Keys(strlit "bs")ltac:(discriminate)) (Keys(strlit "ts")ltac:(discriminate))D B _).
intros a Cell;apply Keep;[pose proof(YJm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell);lia|].
exact(Yt4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.
Lemma YiXO(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ws0 kb X ptr len key st pad frontier ret:let builder:=BuilderKeyBuffer buf in let Tables:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first in w2n frontier<=w2n ws0 ->w2n ws0<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yda cacheTag s bs pl rows n bo arr tx log buf msg fence first ws0 kb X ->mapped s ->Tables s ->Yaw s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,account_snapshot s en bs tx/\ Yda cacheTag en bs pl rows n bo arr tx log buf msg fence first ws0 kb X/\ reached(Yh guestFn_set_code)s Yjj en/\ mapped en/\Tables en/\Yaw en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcM hp 32 a ->YC hp 32 a) /\ Ygpn s en bs tx msg fence first hp/\YfW s en tx msg/\YrU s en bs tx msg/\ YkQ s en/\YFN s en bs tx msg fence first/\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros builder Tables Low0 Ws BL LT Seed M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(YgqF s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ymf _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(Yfuf s en bs pl rows n bo arr tx log builder msg fence first hp next R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YON s en bs tx msg fence first hp next(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _) (or_intror(YkW bs pl rows n bo arr tx log builder fence first)) (fun a L U _=>Above a L U)Links)as Le.
destruct(Ygpo s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists en,fin,hp;split.
{ refine(YiRM cacheTag bs pl rows n bo arr tx log buf msg fence first ws0 kb X s en hp Seed H D B _).
intros a A U;apply W;[lia|now left]. }
split.
{ destruct Seed as(Rx&item&address&L& (Placed&Prefix) &Gaps&Loc0&High&Rows&Saved).
split;[exact(Yex en bs tx msg fence first X _(P X Rx)(fun b k I=>or_introl I))|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Saved))))).
- refine(YiXN s en ws0 item kb bs pl rows n bo arr tx log builder msg fence first hp next Ws Placed Prefix H Top Align ltac:(lia)_ D B _).
+intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+intros a A U;apply W;[lia|now left].
- exact(YhME s en bs pl rows n bo arr tx log buf address msg fence first(Yq1 tx cacheTag)hp next L BL LT H Align ltac:(lia)Gl D B Above Rows). }
refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(conj(Ygiz s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YC.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(YoB hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Ydf s hp p H Ptr)in Bound;lia].
Qed.
End TrackCache.
End QcWS.
Module QcWT.
Import Qss Qc0.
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
Import QaC QfJ Qcw QLN Qbj9 Qb3 Qui QbgI QbjR QbgJ Qas QZ QT QU Qv8 QaE Qcr QQ Qac QJ QaV Qab Qmq QFe QcWS QcTU QcQG Qkf QY QaK QN Qat QJi Qbs Qco Qlf QjE Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YiXP bs tx msg fence first pl rows n bo arr log buf ws kb X(s t:state 64 HostMemory.HostMemory)ptr len key st pad frontier ret lower:let builder:=BuilderKeyBuffer buf in let Hold:=fun u:state 64 HostMemory.HostMemory=>Yda cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X in w2n frontier<=w2n ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Hold s ->mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n bs ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->YiIn bs tx msg fence first s x hash ->(forall a,YcM hash 32 a ->YC hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Hold x ->Y4o bs tx msg fence first x y/\Hold y/\account_snapshot x y bs tx) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->YiIn bs tx msg fence first s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Hold x ->Y4o bs tx msg fence first x y/\Hold y/\account_snapshot x y bs tx) ->Hold t/\account_snapshot s t bs tx.
Proof.
intros builder Hold Floor Ws BL LT Seed M R Links Code Len Addr Scratch Low Run Time Publish Account.
destruct(YiXO cacheTag s t bs pl rows n bo arr tx log buf msg fence first ws kb X ptr len key st pad frontier ret Floor Ws BL LT Seed M R Links Code Len Addr Scratch Low Run)as(en&fin&hp&Snap&Held&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved&Updates&Back).
assert(Initial:YiIn bs tx msg fence first s en hp).
{ split;[|exact Own].
refine(conj Le(conj(YM8 s en High)(conj _(conj Preserved C)))).
intros owns T;exact(Yd3 en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached Yjj en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>YiIn bs tx msg fence first s x hp/\Hold x/\account_snapshot s x bs tx).
assert(Current:forall x,I x ->Yam x bs pl rows n bo arr tx log builder msg fence first).
{ intros x(((_&_&P&_) &_) &_);exact(P(YS bs pl rows n bo arr tx log builder fence first)R). }
assert(Move:forall x y,mapped y ->Yj y=Yj x ->I x ->I y).
{ intros x y My E(Px&Hx&Sx);split;[|split;[exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT E Hx)|exact(Yd5 s x y bs tx E Sx)]];pose proof Px as((L&_) &_).
apply(YiIo bs tx msg fence first s x y hp Px).
refine(conj(Ycc x y E L)(conj(YM8 x y(Ynr x y E)) (conj(Ya4 x y _ _ _ _ _ E)(conj _(YgV x y _ _ E))))).
intros owns Rt b size O Lb a W;exact(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)E). }
assert(Pfin:I fin).
{ refine(YgqH en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(conj Held Snap))).
- intros x Px;destruct(Current x Px)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px.
pose proof(Current x Px)as Rx.
destruct Px as(Px&Hx&Sx);split;[|split;[exact(YiRO cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X p top BL LT Frame Keys Hx)|exact(Ycg s x y bs tx Sx(YiRM cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y p Hx(table_heap_before _ _ _ _ Frame)(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame) (fun a _=>table_older_words _ _ _ _ Frame a))) ]].
apply(YiIo bs tx msg fence first s x y hp Px).
destruct(Ygpp x y bs pl rows n bo arr tx log builder msg fence first p top Frame Rx)as(P&Rec&Rep).
refine(conj(YuA x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)p top Rx Frame(proj1(proj1 Px)))(conj _(conj P(conj _ Rec)))).
+apply YM8.
destruct Frame as[H T Al Span _ _ D _ _].
split;[exact Keep|split].
*intros k J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D|intros low(q&Q&Bound)].
exists top;split;[exact T|rewrite(Ydf x p q H Q)in Bound;lia].
+apply(Ygiz x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot(Px&Hx&Sx)Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
destruct(Publish x y v tab desc hp Site Mx Px Words T K V Slot Body Ty Hx)as(E&Hy&Sy);exact(conj(YiIo bs tx msg fence first s x y hp Px E)(conj Hy(Ycg s x y bs tx Sx Sy))).
- intros b x y v Which Hit Inh(Px&Hx&Sx)Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
destruct(Account b x y v hp Which Site Mx Px(Inh key Key)Body Ty Hx)as(E&Hy&Sy);exact(conj(YiIo bs tx msg fence first s x y hp Px E)(conj Hy(Ycg s x y bs tx Sx Sy))). }
exact(proj2(Move fin t(YI _ _ _ _ Run M)Back Pfin)).
Qed.
End TrackCache.
End QcWT.
Module QcWU.
Import QsZ QcQH QgL QcQP Qdv Qac.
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
Import QaC QZ QT Qcu Qan Qao QQ QJ QaV Q3d QcQR QcQG QY QN QG Qbs QcWN QcWO QcWP QcWR QcWT QcTU QE4 Qas QbX Qai QaE Qf7 Qa9 Qlf QjE Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygj).
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Lemma YiXQ input ctxt s0 k lower(en z:state 64 HostMemory.HostMemory)result child message bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Qcu.finish_body en ->evaluate(Qcu.finish_body,en)=(result,z) ->lower<=clock z ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya6 start ws ->YbF en log -> (exists key,Yl en message 32=panSem.Word key/\ w2n child+280<=w2n(message+n2w 32)%w/\Ycj en bs tx msg fence first key) ->YiRP cacheTag en child message bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros D start M Base U P Reach End Cut Before After Work Names(addr&Target&Above&Held)x y rv hp len key At Frame Mx A Eq Zero Code Len Addr Cell Msg Small Range Pass Links Run Seed.
pose proof(YaP _ _ _ _ At)as Time;rewrite End,Run in Time;cbn[snd]in Time.
pose proof Seed as(_&item&address&L& (Placed&Cache) &_&_&_& (_& (_&_&_&_&_&Rx&_) &_) &_).
destruct(Ylq x ws bs item(proj1 Cache)Placed)as(Wbase&Span).
assert(Ident:key=addr)by(rewrite(Msg Above),Target in Cell;congruence).
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(Yci en x bs tx msg fence first key Pass Held)as Made.
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M Reach).
pose proof(reached_trans _ _ _ _ _ _ Reach At)as Root.
pose proof Rx as(_&_&_&_&_&_&_&BL&_&_&_&_&Bs&Ts&_).
assert(Jx:YbF x log)by exact(YmB Qcu.finish_body en _ x log(proj1 Me)ltac:(split;reflexivity)At Names).
pose proof(proj2(YiXH input ctxt s0 k x root x bs tx log D Root(reached_root _ _)Bs Ts(proj1 Jx)BL))as Gap.
assert(Low:w2n YG<=w2n bs)by(pose proof(proj1 Work);lia).
exists ws,kb.
refine(YiXP cacheTag bs tx msg fence first pl rows n bo arr log buf ws kb X x y hp len key _ _ _ rv lower(proj1 Work)ltac:(lia)Before After Seed Mx Rx Links Code Len Addr(YfrE start x M Base Root)Low Run ltac:(lia)_ _).
- intros u v w tab desc hash Hit Mu((Lu&_) &Hash)Q T K V Slot Body _ Hu.
refine(YiXK cacheTag start x u v bs pl rows n bo arr tx log buf msg fence first tab hash desc w ws kb X M(reached_trans _ _ _ _ _ _ Root Hit)Rx Lu Hash Q Before After _ Slot T K V Body Hu).
exact(YmB Qcu.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ At Hit)Names).
- intros b u v w hash Which Hit Mu((Lu&_&Pu&_) &_)Name Body TimeV Hu.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(Pu base Rx)as Ru.
pose proof(Yci x u bs tx msg fence first key Pu Made)as Ku.
destruct Which as[->| ->].
+exact(YiXM cacheTag input ctxt s0 k lower x u v key w bs pl rows n bo arr tx log buf msg fence first ws kb X D Root Hit U P Low ltac:(lia)Before After Work Ru Lu Name Ku Body TimeV Hu).
+assert(Ju:YbF u log)by exact(YmB Qcu.finish_body en _ u log(proj1 Me)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ At Hit)Names).
pose proof Ru as(h&_&_&_&_&_&Lim&BLu&TL&MF&Ff&Fh&Bu&Tu&_).
pose proof(proj1(YiXH input ctxt s0 k x _ u bs tx log D Root Hit Bu Tu(proj1 Ju)BLu))as Buf.
assert(Order:Yal bs tx)by(split;[apply YlH;lia|lia]).
assert(E:Y4o bs tx msg fence first u v).
{ pose proof(YiIz input ctxt s0 k D)as Clear.
refine(YiIs bs tx msg fence first u v key w pl rows n bo arr log builder Mu(Pu base Rx)Lu Name Body _ _).
+intros i j r tab value Site Mi(Li&_&Pi&_)Slot T K V Ev.
refine(YiJ6 i j false bs pl rows n bo arr tx log builder msg fence first tab key value r Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)_ Slot T K V Ev).
*right.
exact(Yci u i bs tx msg fence first key Pi(Yci x u bs tx msg fence first key Pu Made)).
*exact(YmB Qcu.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))Names).
+intros i j r Site Mi Step Ev.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))as Path.
destruct Step as(Li&_&Pi&_).
refine(Clear i j bs pl rows n bo arr tx log builder msg fence first r(reached_trans _ _ _ _ _ _ Reach Path)Mi(Pi base(Pu base Rx))Li _ Before ltac:(lia)Ev).
exact(YmB Qcu.finish_body en _ i log(proj1 Me)ltac:(split;reflexivity)Path Names). }
exact(conj E(YiXI cacheTag start u v bs pl rows n bo arr tx log buf msg fence first key w ws kb X M(reached_trans _ _ _ _ _ _ Root Hit)Order Gap After Ru Lu Ju Buf Name Ku Body E Hu)).
Qed.
End TrackCache.
End QcWU.
Module Qoo.
Import Qji.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei Qdv Qaw FrameIterationWork Qa4 Qah Qbq QaR QQ QaH Qai QJ Qab QhP Qha QcW9 QcWK Qqn QfY QN QG Qay.
Import QcWL QcWU Qlf Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiXR input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor(Live:T->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(cut+1) ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YwN start cut ->reached QG.entry_call start driver head ->cut<=high ->YbX bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->YiXC start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
refine(YiXD input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor Live D Layout U P Res H High Geo Addr _).
intros x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step cacheTag child rec parent prev rest Chain Fr Gap PrevLow Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Ty Out ws kb Work Key0 Seed Hit Fc Links Names Sp message key Cell Bound Made.
destruct Geo as(BL&Bo&Arr&Tx&_).
exact(YiXQ cacheTag input ctxt s0 k(cut+1)en z(Some result)child message bs pl rows n bo arr tx log buf msg fence first ws kb _ D M Base U P Hit BodyRun ltac:(lia)BL ltac:(lia)Work Names(ex_intro _ key(conj Cell(conj Bound Made)))).
Qed.
Theorem YiXS input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor(Live:T->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(cut+1) ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YwN start cut ->reached QG.entry_call start driver head ->cut<=high ->YbX bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->YiWK start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start Layout U P Res H High Geo Addr x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step.
destruct(YiXR input ctxt s0 k cut high head bs pl rows n bo arr tx log buf msg fence first floor Live D Layout U P Res H High Geo Addr x y j Pre On Run Ony Time W Lx Hist Ly Inv Head Diff Step)as(Store&Motion&_).
exact(conj Store Motion).
Qed.
End Qoo.
Module QcO.
Import Qiu QcTo QcTt QuW Qji QeP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QeO Qgw Qas Qb0 Qgj QdE QU Qdv QfK Qan QaF FrameIterationWork Qa4 QaG QmH QaR QQ QaH Qb6 Qai Qb5 Qfa QJ Qaj QqQ Qok QmB Qlr Qnt QhP Qha Qpr QiW QoF QqY Qrb Qp1 Qja QjB Qjx QcB QbS Qb1 QaQ QN Qgu QG Qa3 Qay Qco.
Import Qqn QdX QpG Qei Qoo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiXT(start:state 64 HostMemory.HostMemory)lower:=setter_tables_from start lower/\Yh7 start lower/\ Yii start lower/\ YiN4 start lower/\ Yrp start(lower+1) /\ Y1M start(lower+1) /\ YgY start(lower+1) /\ YwN start lower.
Definition YbR(start:state 64 HostMemory.HostMemory)lower:=forall high,lower<=high ->YiXT start high.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition YiXU(start s:state 64 F)lower:=YiN1 start s(lower+1)bs tx msg fence first(payment_history L s) /\ (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->YdU L s a lower ->L a ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->evaluate(Ygg,ep)=(None,b) ->G ep ->YiMr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->YH7(w2n op) ->~(w2n op=71/\YnF owns a) -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\(Ybn a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdU L s a lower ->L a -> (List.In(w2n op)YfS ->YiGX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).
Definition YiXV(start s:state 64 F)lower:=YkO s lower L/\ YiXU start s lower.
End Driver.
Lemma YiXW(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yif start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall x,reached driver s Yb8 x ->YbF x log) ->Y7 s bs tx msg fence first owns ->YjB s msg owns -> (Yoe(Yc9 s) ->Ypv s bs msg(Yc9 s)) -> (forall child,YF s child ->Ybh s child msg) -> (forall ev,YF s ev ->Ybn s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YnF owns s ->YAV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower -> (lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) ->YiXV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower ->YiMx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry(Fuel&Step&Finish&Dispatch).
destruct(Seeds lower(N.le_refl _))as(Ready&Auth&Prologue&Seed&Light&LaunchReady&Layout&Clean).
destruct(Ycm _ _ _ U P)as(Up&Sp).
refine(YiN8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(conj Fuel(conj _(conj Step(conj Finish Dispatch))))).
refine(YiSR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower(fun high H=>proj1(proj2(proj2(proj2(Seeds(high+1)ltac:(lia))))))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ymu _ _ _ _ O))input ctxt s0 k D eq_refl Up Sp(YiC _ _ Ready)Auth(Y4U start lower(lower+1)ltac:(lia)Prologue)ltac:(lia) (proj1 Geo)_ Entry _).
- destruct Geo as(_&A&B&C&_);lia.
- intros high H Pair Heads Pass.
refine(YiWO input ctxt s0 k s lower high bs pl rows n bo arr tx log buf msg fence first floor owns _ D At H Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady Pass(YiXS input ctxt s0 k lower high s bs pl rows n bo arr tx log buf msg fence first floor _ D Layout Up Sp Clean At H Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))).
intros x((R&Link) &_).
exact(conj(proj1 R)(conj(Yex x bs tx msg fence first _ owns(proj1 R)Sub)Link)).
Qed.
End QcO.
Module QcWV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcF Q2I QOP Qcu QbK QbxJ QbJ QaU Q9j QzL QR5 QQ Qp8 Qjh Qac Qaq QJ QaV Qaj Qlr Qnt QcKF QfM QcB QN QTo QnA SiteTracker Qcs Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Definition YiXX(en:state 64 F)lower(watch:word 64):=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcu.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YA8 f=finish_other -> (f<>strlit "state_restore" ->f<>strlit "create_finish" ->YiMn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args) ->G call ->memory call watch=memory en watch ->G z/\memory z watch=memory call watch.
Theorem YiXY(en z:state 64 F)r lower watch:mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=scratchStart ->Yi0d en bs tx msg fence first ->YiMp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower ->YiXX en lower watch ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->memory z watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Calls Other Run Flow Cut Init.
set(Hold:=fun x:state 64 F=>G x/\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->YetF x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E(Rx&Same).
split;[exact(YiMj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y/\Hold y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y&My& ((Ry&W) &Same) &E&D&B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
refine(Yi0q bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcu.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QfM.Yxz Qcu.finish_body en P Qcu.finish_body).
{ refine(YetW Qcu.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yaa _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Yaa _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
split.
2:{ destruct(YfQM en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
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
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yaa _ _ _ _ Lex)as At.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YQv x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YA8 f)eqn:Kind.
- left;unfold YQv;rewrite Kind;exact Logic.I.
- left;unfold YQv;rewrite Kind;exact(YfQM en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site(proj1 R)).
- left;exact(Site(proj1 R)).
- exfalso;rewrite(YhGp f Kind)in Here;exact(YfsC en x site args Lex Here).
- right;intros(Rg&Same).
destruct(Other site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body)Kind Site Rg Same)as(Gy&W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body(set_locals ls(dec_clock x))y o Mx(YetR x y f args body ls rt o Mx(YrR _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Pz:P z).
{ refine(Plan _ _ _(lr0 _ _)(Intro en M(conj Init eq_refl))Run _).
destruct r as[[]|];cbn in Flow|-*;auto. }
exact(proj2(Get z Pz)).
Qed.
End Body.
End QcWV.
Module QcWW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QfJ Qas QT Qdv QbU QU0 QIv QzJ QQ Qac QdK Qaq QJ Qfh QcST QcSQ QcSR Qnt Qb98 QcB Qkq QN Qak Qada Qco.
Open Scope N_scope.
Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Definition YiXZ(root:prog 64):=forall q args s ls rt rv z,reached root entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args undo ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->reg call owns ->Yaw call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->YzR call dir(w2n tx) /\ exists address,Yke call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Theorem YiXa root:mapped entry -> (forall b n,Yaj(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n msg+176<=w2n packet ->YbX bs tx log bo arr floor ->YiXZ root ->YiMk bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns root entry lower.
Proof.
intros M Base Room Bounds Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time(R&Links).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcN s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCj call z rv Eq Ev)as ->.
exact(conj(Ygz call(empty_locals call)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(Ycc call(empty_locals call)eq_refl Links)).
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(Limit&address&Live).
pose proof(YiNo bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns call z address Ms Links Bounds Live(proj2 R)Limit)as Separate0.
split.
+destruct(Y4D call z _ Ev)as(last&W&_& ->).
destruct(YiNm bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns call(empty_locals last) (fun b len K=>Base b len(or_introl K))Separate0 call last eq_refl eq_refl W)as(addr&prior&Seed&Steps).
apply(Ygz last(empty_locals last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(YiNe bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+exact(proj1(Yf28 call z bs pl rows count bo arr tx log buf address msg fence first floor rv Ms Links Bounds(YerQ call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)Live)Ev)).
Qed.
End Writers.
End QcWW.
Module QcWX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT Qdv QU0 QIv QzJ QaU QQ Qac QdK Qaq QJ QcWW QcSS Qb98 QcB QN Qat Qae Qak Qada Qco.
Open Scope N_scope.
Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Theorem YiXb root:mapped entry ->YbX bs tx log bo arr floor ->YiXZ entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->forall q args s body ls rt r z,reached root entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reg call owns/\Yaw call ->forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->forall p,YC b len p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time(R&Links)b len L Size End p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcN s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCj call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_&address&prior&Live&Floor).
destruct(Y4D call z _ Ev)as(last&W&_& ->).
destruct(YMS call last bs pl rows count bo arr tx log buf address msg fence first floor Ms Links Bounds(YV7 call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_&_&_&Pass).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_) &_).
assert(Below:forall top,Yn call top ->w2n b+len<=w2n top).
{ intros top Q;change(Yn call hp)in H;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction call bs pl rows count bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links End)as Group.
exact(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell).
Qed.
End Writers.
End QcWX.
Module QcWY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qas Qgj Qdv QcF QbU Q2I QOP Qcu QbK QbJ QaU QQ Qac Qaq QJ QcWW QcWX QcWV QMD QcKE Qnt QcKF QcB QY QN Qat SiteTracker QG Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Definition YiXc(en:state 64 F)lower(watch:word 64):=forall site f args x body ls rt r z, (f=strlit "create_finish" \/f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata") ->lreach Qcu.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YiMn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z f args ->G call ->memory call watch=memory en watch ->memory z watch=memory call watch.
End Body.
Lemma YiXd f:finish_allow f=true ->YA8 f=finish_other ->f<>strlit "state_restore" ->f=strlit "create_finish" \/f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success" \/f=strlit "set_retdata".
Proof.
unfold finish_allow;rewrite existsb_exists.
intros(g&In&Same);apply bool_decide_spec in Same;subst f.
cbn[finish_names List.map List.In]in In.
repeat destruct In as[<-|In];try contradiction;try discriminate 1;intuition.
Qed.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Theorem YiXe initial(ep en:state 64 F)lower base len watch:mapped initial ->reached QG.entry_call initial Ygg ep ->mapped ep ->reached Ygg ep Qcu.finish_body en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbX bs tx log bo arr floor ->YiXZ ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygg ->YGf ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygg ->Yi0d en bs tx msg fence first ->88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->YC base len watch ->YiXc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->YiXX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Low Size High Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(Yaa _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+exact(YiXa ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygg M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+exact(YiXb ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygg M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:YiMn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Yi0c en x site args rec kid bs tx msg fence first body ls rt(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+pose proof(YbD _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YiMo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns initial site x body ls rt f args o y lower M0(reached_trans _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room(YrR _ _ _ _ _ At Empty)Enter Body End(Yi0Z ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygg body _ Inside All)Other R).
+exact(Four site f args x body ls rt o y(YiXd f Pick Kind Diff)Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End QcWY.
Module QcWZ.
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
Import QaC QfJ QNq Qas QdE Qdv Qel QU0 QzJ Qb4g Qkx QaE Qng QQ Qab Qfh QcST Qb98 Qf1 QjN QN Qat QaT Qae Qa8 Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YiXf {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor prior:let builder:=BuilderKeyBuffer buf in mapped en ->Yaw en ->YbX bs tx log bo arr floor ->Ysg en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->witer journal_guard journal_body en last ->Ysg last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W.
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
pose proof(YerV en last tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv W)as(cnt&items&Next).
exists cnt,items;exact Next.
Qed.
Section RestoreStart.
Context {F:Type}(bs pl rows n bo arr tx log buf dir msg fence first:word 64).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,YrD s dir(w2n tx)parts records zones index.
Definition YiXg(s:state 64 F):=Frozen s/\exists address,Yke s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Lemma YiXh(x y:state 64 F):mapped x ->Yj y=Yj x ->YiXg x ->YiXg y.
Proof.
intros M E(Hold&address&Live);split.
- refine(frozen_same tx dir x y M Hold(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)_ _ _);rewrite(f_equal(@globals _ _)E:globals y=globals x);reflexivity.
- exists address;exact(YW4 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Live).
Qed.
Theorem YiXi(a ep:state 64 F)frames floor cell packet bytes:mapped a ->Yaw a ->YbX bs tx log bo arr floor ->YfZ bs pl rows n bo arr tx log buf msg fence first a frames ->Ym6 a bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YzR a dir(w2n tx) ->evaluate(QdE.epilogue_call,a)=(None,ep) ->YiXg ep.
Proof.
intros Ma Links Bounds(_&_&_&address&lo&prior&Low&State&Floor&_)Packet Limit Epi.
assert(Start:Frozen a).
{ destruct Packet as(hp&p&r&z&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_).
destruct Limit as(top&parts&records&zones&Dir&Reads).
pose proof(proj1 Dir)as A;unfold Yn in A,H;rewrite H in A;injection A as<-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }
assert(Seed:YiXg a).
{ split;[exact Start|exists address,prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low(Floor p R))]]. }
destruct(YeYE a ep(proj1 Ma)Epi)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- exact(YiXh a ep Ma Eq Seed).
- assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
destruct(YiXh a e Ma Fe Seed)as(Hold&addr&items&Live&Fit).
pose proof(Ycc a e Fe Links)as L.
pose proof(proj1(YMS e last bs pl rows n bo arr tx log buf addr msg fence first floor Me L Bounds(YV7 e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first items Live)W))as Ml.
apply(YiXh last ep Ml Fl).
split.
+exact(YiNn bs pl rows n bo arr tx log buf dir floor msg fence first e last addr items Me L Bounds Live Fit Hold W).
+exists addr,items;split;[|exact Fit].
exact(YiXf e last bs pl rows n bo arr tx log buf addr msg fence first floor items Me L Bounds Live W).
Qed.
Theorem YiXj(x y:state 64 F)floor:mapped x ->YbX bs tx log bo arr floor ->YiXg x ->YlS x y ->YzR y dir(w2n tx) /\ exists address,Yke y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros M(BL&LB&BA&AT&_) ((parts&records&zones&index&Seed) &address&prior&Live&Fit) (G&D&B&W).
pose proof Live as(rn&_&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_).
assert(Ptr:Yn y hp)by(unfold Yn;now rewrite G).
split.
- apply(YhZs y dir _ parts records zones index).
refine(YOw x y dir _ _ _ _ _ hp hp Seed M H Ptr(N.le_refl _)D B _ _ _);[now rewrite G|now rewrite G|].
intros b len P a C;apply W.
destruct Seed as(h&Dir&_&_&Ready).
pose proof(proj1 Dir)as A;unfold Yn in A,H;rewrite H in A;injection A as<-.
change(w2n hp<=scratchStart)in Max;unfold YC in C.
destruct P as[J|I].
+pose proof(Yn1 _ _ _ _ _ _ Dir b len J)as(_&_&End);lia.
+destruct Ready as(L&Width&Wide&Content).
pose proof(YhM _ _ _ _ _ _ Content L Wide b len I)as(_&_&End);lia.
- exists address,prior;split;[|exact Fit].
refine(YerR x y hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live _ _ _ _ BL ltac:(lia));try now rewrite G.
constructor;[exact H|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
End RestoreStart.
End QcWZ.
Module QcWa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak Qaf Qav Qaq QJ Qbp QQ QNq Qxw Qbgf Qao QaG Qcu Qgj Q7N QPW QDO QjD QN QT Qab.
Open Scope N_scope.
Definition YiXk(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "state_restore") |_=>false end.
Definition YiXl(f:funname):=negb(existsb(fun k=>bool_decide(f=k))(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"finish_child";"frame_epilogue";"main";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).
Local Example no_nested_restore:forallb(YaF YiXk YiXl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma restore_free {F} p(s:state 64 F)q u args:code s=Yi ->excludes_site YiXk YiXl p=true ->reached p s q u ->YN q(strlit "state_restore")args ->False.
Proof.
intros C Check Path Here.
pose proof(YaU YiXk YiXl no_nested_restore p s q u C Check Path)as Bad.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
Qed.
Definition YiXm(p:prog 64):=forall {F}(s:state 64 F)child q u args,mapped s ->YF s child ->YH child ->reached p s q u ->YN q(strlit "state_restore")args ->YlS s u.
Lemma YiXn p:excludes_site YiXk YiXl p=true ->YiXm p.
Proof.
intros E F s child q u args M A R Path Call.
exfalso;exact(restore_free p s q u args(proj1 M)E Path Call).
Qed.
Lemma YiXo k sh e p:YiXm p ->YiXm(Dec k sh e p).
Proof.
intros P F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)];[contradiction|].
inversion Step;subst;exact(P _(set_var k val s)child _ _ _ M A R Rest Call).
Qed.
Lemma YiXp p t:YiXm p ->excludes_site YiXk YiXl t=true ->YiXm(Seq p t).
Proof.
intros P Free F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)];[contradiction|].
inversion Step;subst.
- exact(P _ _ child _ _ _ M A R Rest Call).
- exfalso;eapply restore_free;[|exact Free|exact Rest|exact Call].
exact(YJ _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
Qed.
Lemma YiXq g p t:YiXm p ->YiXm t ->YiXm(If g p t).
Proof.
intros P Q F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)];[contradiction|].
inversion Step;subst;destruct(negb _)in Rest;[exact(P _ _ child _ _ _ M A R Rest Call)|exact(Q _ _ child _ _ _ M A R Rest Call)].
Qed.
Lemma YiXr:YiXm Y1u.
Proof.
intros F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(_& <-)|(a&x&Step&Rest)].
- repeat split;intros;reflexivity.
- inversion Step;subst;exfalso.
refine(restore_free _(set_locals _ _)q u args _ _ Rest Call);[exact(proj1 M)|].
eapply YeP;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
Qed.
Lemma YiXs:YiXm YbOY.
Proof.
rewrite create_handler_shape;apply YiXo.
intros F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)].
{ destruct Call as[Bad _];discriminate Bad. }
inversion Step;subst.
- exfalso;refine(restore_free _(set_locals _ _)q u args _ _ Rest Call);[exact(proj1 M)|].
eapply YeP;[exact no_nested_restore|exact(proj1 M)|eassumption|reflexivity].
- assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(Yh guestFn_create_finish,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as Eq;subst body.
match goal with E:evaluate(_,?en)=(Some(Exception _ ?err),?z) |- _=>destruct(YgkC en child z err M A E)as(G&D&B&W)end.
assert(Fee:YOT s u0 child).
{ refine(conj G(conj D(conj B _)));intros a H;apply W;intros i I;apply H;cbn in I|-*;tauto. }
rewrite deposit_exception_shape in Rest.
destruct(Ya5 _ _ _ _ Rest)as[(<- &_)|(p&y&Next&Hit)];[contradiction|].
inversion Next;subst.
+pose proof(@YiXr F(set_var(strlit "err")exn(set_locals(locals s)u0))child q u args)as Here.
assert(Mu:mapped u0)by(eapply YI;[eassumption|exact M]).
assert(Au:YF u0 child)by(unfold YF;change(globals u0=globals s)in G;now rewrite G).
destruct(Here Mu Au R Hit Call)as(G1&D1&B1&W1).
refine(conj(eq_trans G1 G)(conj(eq_trans D1 D)(conj(eq_trans B1 B)_))).
intros a Low;exact(eq_trans(W1 a Low)(YgkM s u0 child R Fee a Low)).
+exfalso;refine(restore_free _ _ q u args _ _ Hit Call);[|reflexivity].
exact(YJ _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Step)Next)).
Qed.
Lemma YiXt:YiXm Qcu.finish_body.
Proof.
do 11 apply YiXo.
apply YiXp;[change(YiXm YcE)|vm_compute;reflexivity].
destruct failed_prefix_shape as(First&Snap&Cond).
rewrite First;apply YiXq;[|apply YiXn;reflexivity].
rewrite Snap;apply YiXo;rewrite Cond;apply YiXq;[exact YiXs|exact YiXr].
Qed.
Lemma YiXu:YiXm Ygg.
Proof.
apply YiXo.
intros F s child q u args M A R Path Call.
destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(a&x&Step&Rest)];[destruct Call as[Bad _];discriminate Bad|].
unfold YHQ in Step;inversion Step;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)finish_decl L)as ->end.
exact(@YiXt F(set_locals ls(dec_clock s))child q u args M A R Rest Call).
- exfalso;refine(restore_free _ _ q u args _ _ Rest Call);[|reflexivity].
exact(YJ _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
Qed.
End QcWa.
Module QcWb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QcF QbK QaU QQ Q7Y QbDo Qaz QdK QJ Qnt Q7R QcB Qarg QN Qat Qap Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Lemma YiXv(x z:state 64 F)args body ls rt r watch:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n tx ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YiMn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "set_retdata")args ->G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold YiMn in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev&Active&Placed&Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_&TF&FM&_);lia. }
refine(proj2(Yg6R bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun a=>a=watch)x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End(proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(Qarg.Ye2b x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg6Q bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
Qed.
Lemma YiXw(x z:state 64 F)args body ls rt r base len watch:mapped x ->owns base len ->YC base len watch ->w2n watch+8<=scratchStart ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YiMn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "rollback_child_access")args ->G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Cell Below Enter call Body End Site R.
unfold YiMn in Site.
assert(Nd:bool_decide(strlit "rollback_child_access"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Rd in Site.
destruct(YcN x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(proj2(YetY call z child rv Mx Ch Ac St Body)watch Below).
*destruct(Site Different R)as(Bs&Tx&Msg&ch&h&ac&sk&Ch&Fr&Access&Links&_).
destruct(YaC YE(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfQi call z bs tx msg fence first owns ch h ac sk rv k Mx Ch Fr Access Links(proj1(proj1 R))Bs Tx Msg Body Work)as(_&_&Keep&_).
exact(Keep base len watch Owned Cell).
Qed.
End Body.
End QcWb.
Module QcWc.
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
Import QbOU QT QQn QcF Qao QfB QaU QQ QdK QJ Qnt QcB QN SiteTracker Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcQB.
Import extra.
Import SourceSemantics.
Import Qas Qej Qkf QaT.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Definition YiXx(u:state 64 F)parent:=exists previous rest,Yg8 u parent/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord previous) /\ YcF u parent previous/\Y8D u parent previous rest bs tx msg fence first.
Lemma YiXy(x z:state 64 F)args body ls rt r watch:mapped x ->w2n watch+8<=w2n tx ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YiMn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "incorporate_child_on_success")args ->G call ->memory z watch=memory call watch.
Proof.
intros Mx Low Enter call Body End Site R.
unfold YiMn in Site.
assert(Nd:bool_decide(strlit "incorporate_child_on_success"=strlit "set_retdata")=false)by(vm_compute;reflexivity).
assert(Nr:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
assert(Rd:bool_decide(strlit "incorporate_child_on_success"=strlit "incorporate_child_on_success")=true)by(apply bool_decide_spec;reflexivity).
rewrite Nd,Nr,Rd in Site.
destruct(Site R)as(parent&Active&Placed&Nonempty).
destruct(YcN x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(Yeth call parent))as[Zero|Other].
- pose proof(proj1(proj1 R))as(hp&os&fs&ws0&Ptr&Al&Max&_&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Max.
exact(proj2(proj1(Yeti call z parent rv Mx Active Placed Zero Body))watch ltac:(lia)).
- exact(proj2(Nonempty Other)watch Low).
Qed.
End Body.
End QcWc.
Module QcWd.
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
Import QcWb Qaq SiteTracker.
Import Qay QcWc QQn Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition YiXz(en:state 64 F)lower:=forall site args x body ls rt r z,lreach Qcu.finish_body en site x ->YN site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->G call ->forall parent,YF x parent ->YH parent ->~Yeth call parent ->YiXx bs tx msg fence first x parent.
Definition YiY0(en:state 64 F)lower(watch:word 64):=forall site args x body ls rt r z,lreach Qcu.finish_body en site x ->YN site(strlit "create_finish")args ->QJ.entry_call x(strlit "create_finish")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YiMn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "create_finish")args ->G call ->memory call watch=memory en watch ->memory z watch=memory call watch.
Definition finish_body_words(s:state 64 F)lower(sel:word 64->N->Prop):=forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a lower ->L a ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo a Ygg ep ->evaluate(Ygg,ep)=(None,b) ->G ep ->forall en r z,reached Ygg ep Qcu.finish_body en ->child_run YHQ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->Yj en=Yj ep ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->Yi0d en bs tx msg fence first ->YiXz en lower/\ forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->YC base len p ->YiY0 en lower p.
  Definition covered_finish_inputs(start s:state 64 F)lower sel:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a lower ->L a ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->evaluate(Ygg,ep)=(None,b) ->G ep ->Yfw dir(w2n arr+128) (w2n tx)sel a -> (exists pre,Qbq.driver_prefix s pre/\Yan Yar pre=true/\ lower+1<=clock pre/\Yj a=Yj pre/\YbZ start pre/\ Yi0e pre bs tx msg fence first) /\ YiMr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower).
Theorem finish_arm_words start s lower sel:mapped start ->reached QG.entry_call start driver s -> (forall a,reached driver s Ybo a ->YbF a log ->YGf a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo) -> (forall base len,sel base len ->24<=len) ->(forall base len,sel base len ->owns base len) ->mapped s ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n arr+128 -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbX bs tx log bo arr floor -> (forall a,YdU L s a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) ->covered_finish_inputs start s lower sel ->finish_body_words s lower sel ->forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->Yfw dir(w2n arr+128) (w2n tx)sel a ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo a Ygg ep ->evaluate(Ygg,ep)=(None,b) ->forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->YC base len p ->memory b p=memory ep p.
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
refine(YiXe bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ep en lower base len p M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Path)) (YI _ _ _ _ Epi Ma)HereEn(YrR _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames ltac:(lia) (Sizes base len Pick)High Cell _).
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
End QcWd.
Module QcWe.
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
Import Qbzs QU QjD Qcu QsL Qao QfB QaG QbRQ QP8 Qaq QJ Qab QcWd QcQX QcQW QcQV QcQB QcQc QTK QN SiteTracker.
Import QZ QcQU Qej QtH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Lemma YiY1(en s x:S)site args:code en=Yi ->reached Qcu.finish_body en Yeo s ->lreach Qcu.finish_body en site x ->YN site(strlit "incorporate_child_on_success")args ->Yj x=Yj s.
Proof.
intros M Visit Lex Call.
pose proof(YiJG en s M Visit)as At.
destruct(Yg7S en x site args Lex Call)as[Arm|Arm].
- destruct(Yg7T en x site args Lex Call Arm)as(sn&mid&ds&v&_&_&_&_&D&_&_&_& -> &_).
rewrite(YfsF en ds s D At);reflexivity.
- destruct Arm as(ds&D&_&_&_& -> &_).
rewrite(YfsF en ds s D At);reflexivity.
Qed.
Theorem YiY2(en s:S)child rec parent prev rest kind message bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower:code en=Yi ->reached Qcu.finish_body en Yeo s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->YH child ->w2n child+280<=w2n parent ->YiJT en s child rec parent prev kind message ->Yg8 en parent ->YcF en parent prev ->Y8D en parent prev rest bs tx msg fence first ->YiIf en bs tx msg fence first -> (kind=n2w 2 ->forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->deposit_effect en mid child parent prev rest bs tx msg fence first) ->YiXz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M Visit Ev Cur Fc Gap Switch Placed Full0 Resources Roots Create site args x body ls rt r z Lex Here Enter call Eval End Time Reg p Active Fr Nonempty.
pose proof(YiY1 en s x site args M Visit Lex Here)as Eq.
assert(G:globals x=globals s)by exact(f_equal globals Eq).
assert(p=parent)by(unfold YF in Active,Ev;rewrite G,Ev in Active;now injection Active).
subst p.
assert(Mid:exists mid,Yj x=Yj(YfO mid parent prev) /\ deposit_effect en mid child parent prev rest bs tx msg fence first).
{ destruct Switch as[(_&A&_)|(Two&sn&mid&L&Same&K&Ch&Msg&Run&_&Sw)].
- exists en;split;[exact(eq_trans Eq A)|].
split;[split;intros;reflexivity|split;[|intros;assumption]].
split;[exact Full0|split].
+split;[reflexivity|split;[intros;assumption|split;intros;reflexivity]].
+split;[intros Q R;exists Q;split;[exact R|intros;assumption]|intros;assumption].
- exists mid;exact(conj(eq_trans Eq Sw)(Create Two sn mid L Same K Ch Msg Run)). }
destruct Mid as(mid&Sw&Effect).
destruct Effect as((High&Keys) &Transfer&Back).
destruct(YiJF en mid parent prev rest bs tx msg fence first Transfer Back Resources Roots)as(Rm&_).
destruct(YiIh mid x parent prev rest bs tx msg fence first Sw Rm)as(Rx&_).
pose proof Transfer as(Full& (D&Grow&Cells&_) &_).
assert(Mem:memory x=memory mid)by exact(f_equal memory Sw).
assert(Keep:forall i,i<=232 ->Yl x parent i=Yl en parent i).
{ intros i I;unfold Yl;rewrite Mem;apply High.
rewrite frame_offset by(first[exact Fr|lia]);lia. }
exists prev,rest;split.
- destruct Placed as(b&sp&cap&fp&top&W).
exists b,sp,cap,fp,top;rewrite !Keep by lia.
rewrite(f_equal globals Sw:globals x=globals(YfO mid parent prev)).
cbn[YfO set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite(Keys(strlit "scratch_ptr")),(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W.
- split;[now rewrite G|split;[|exact Rx]].
refine(Yop en x parent prev Full(eq_trans(f_equal memaddrs Sw)D)_ _).
+intros l A;destruct(Grow l A)as(h&H&B).
exists h;rewrite(f_equal globals Sw:globals x=globals(YfO mid parent prev)).
cbn[YfO set_global set_globals globals];rewrite !FLOOKUP_UPDATE;auto.
+intros;rewrite Mem;now apply Cells.
Qed.
End QcWe.
Module QcWf.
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
Import Qbzs QU QjD Qcu QsL Qao QfB QP8 QJ Qab QcWd QcQX QcQW QcQB QcQc QTK QN SiteTracker.
Import QcWe QbRf Qbgd Qc5 QQ QZ QaU Qck QbK Qac Qvy QbN QaC Qas QaQ Qej.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiY3(en z:S)child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower r:mapped en ->YaH en child rec((parent,prev)::rest) ->empty_word en ->YH child ->w2n child+280<=w2n parent ->Yg8 en parent ->YcF en parent prev ->Y8D en parent prev rest bs tx msg fence first ->Y7 en bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r -> (forall message,Yjk en rec parent prev(n2w 2)message ->forall sn mid,reached Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->Yl mid rec 8=panSem.Word prev/\deposit_effect en mid child parent prev rest bs tx msg fence first) ->YiXz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros M(A&R&Sp) (empty&Empty)Fc Gap Out Full Resources Tables Cover Run Flow Create.
assert(Roots:YiIf en bs tx msg fence first).
{ exists owns;split;[exact Tables|split;[apply Cover;left;left;left;auto|split;apply Cover;[left;right;auto|right;auto]]]. }
assert(Link:exists kind message,Yjk en rec parent prev kind message).
{ inversion Sp as[|? ? a b k m fs Kind Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k,m;exact Saved. }
destruct Link as(kind&message&Link).
destruct r as[result|];[|contradiction].
assert(Returned:((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct result as[| | | |rv|tag ex|evt];try contradiction.
- left;exists rv;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
assert(Keep:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ enough(Dispatch:exists s last,reached Qcu.finish_body en Yeo s/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) /\ evaluate(Yeo,s)=(Some result,last) /\Yj last=Yj z).
{ destruct Dispatch as(s&last&Visit&Cur&Exec&Same).
pose proof(proj2(Yb6h s last _(proj1(path_mapped _ _ _ _ M Visit))Exec))as K.
rewrite<-(f_equal globals Same:globals last=globals z),K;exact Cur. }
destruct(decide(kind=n2w 2))as[->|Diff].
- destruct(creation_cut en z child rec parent prev message result(proj1 M)Returned R A Link Run)as(sn&mid&Path&Eq&K&Ch&Msg&Body&Resume).
destruct(Resume(proj1(Create message Link sn mid Path Eq K Ch Msg Body)))as(s&last&Visit&_&Cur&_&_&_&_&Exec&Same&_).
exists s,last;auto.
- assert(OK:result<>Error)by(destruct Returned as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Y en z child rec parent prev kind message result OK R A Link Diff Run)as(s&last&Visit&_&Cur&_&_&_&_&Exec&Same&_).
exists s,last;auto. }
destruct(YiJV en z child rec parent prev kind message result empty M A R Empty Link Returned Run Keep)as(s&last&Visit&Ev&Cur&_&_&_&_&Switch&_).
refine(YiY2 en s child rec parent prev rest kind message bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower(proj1 M)Visit Ev Cur Fc Gap Switch Out Full Resources Roots _).
intros ->sn mid Lex E K C Msg Eval.
exact(proj2(Create message Link sn mid(Yaa _ _ _ _ Lex)E K C Msg Eval)).
Qed.
End QcWf.
Module QcWg.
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
Import QN Qao Qb0 Qos QbE Qcn.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaK Qb8t Qjm QZ Qbu Qcy QaC Qau Qiv.
Lemma YiY4 {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->YLD s bs tx msg ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya7 s child rec ->Yae s child ->Ybh s child msg ->Yfj bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables(Cache&Idx&Aa&Ak)Fr Low Gap St Buf Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
split.
{ refine(YgQ s _ _ _ _ _ _ _ _ _ _ _ _ Tables _).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
exists bs,tx;auto. }
split;[|exists child,rec;exact(conj Fr(conj Gap(conj St Buf)))].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yl s msg 152=Word(Yq a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yl s msg 160=Word(Yq b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Ya9 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya9 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Y8(memory s)msg 152=Yq a)by(change(theWord(Yl s msg 152)=Yq a);now rewrite WordA).
assert(B:Y8(memory s)msg 160=Yq b)by(change(theWord(Yl s msg 160)=Yq b);now rewrite WordB).
assert(Apart:a<>b)by(intro Same;subst b;change(Yau a=20)in Wa;change(Yau a=52)in Wb;lia).
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB(fun E=>Apart(Ya9 s hp hp a b RA RB E))) (conj(YdAv s hp a child RA Floor)(YdAv s hp b child RB Floor))))))).
Qed.
End QcWg.
Module QcWh.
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
Import QaC QfJ Qb8v Qui Qas QZ QdE QU Qdv QU0 QAI QzJ Qb4g QaE QdO Qw8 Qng QQ Qab Qf1 QOv QjN QN QaT Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YiY5 {F}(w u:state 64 F)bs pl rows n bo arr tx log buf address msg fence first prior wv:let builder:=BuilderKeyBuffer buf in mapped w ->Ysg w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->evaluate(journal_body,dec_clock w)=(None,u) ->YrU w u bs tx msg.
Proof.
intros builder Mw LiveW Guard Nz B.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets& (h&os&fs&ws&Lay) &_&Ext&Cv).
destruct(Yaps w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeJW(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhD log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhD log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite FrEn;exact Mw).
refine(YAX w fin u bs tx msg _(Yz0 fin u bs tx msg FrU)).
intro R.
refine(Yf1U w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv LiveW FrEn Men R _ T K _).
- assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
destruct Known as[(off&I&_&Sl)|[Eq|Rg]].
+left;exists off;split;[cbn in I|-*;tauto|unfold Yl;rewrite Mem;exact Sl].
+pose proof LiveW as(_&_&_&_& (hp1&outer1&members1&_&_&Id& (_&Slot&_) &_) &_).
left;exists 32;split;[cbn;auto|unfold Yl;rewrite Mem,Eq,<-Id;exact(proj2 Slot)].
+now right.
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0|exact Eval].
Qed.
Theorem YiY6 {F}(en last:state 64 F)bs pl rows n bo arr tx log buf address msg fence first floor:let builder:=BuilderKeyBuffer buf in mapped en ->Yaw en ->YbX bs tx log bo arr floor ->YsU en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ->witer journal_guard journal_body en last ->YrU en last bs tx msg.
Proof.
intros builder M Links(Before&After&Bo&Arr&_) (rn&prior&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W.
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
enough(H:mapped last/\YrU en last bs tx msg)by exact(proj2 H).
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact(conj M(Yz0 en en bs tx msg eq_refl)).
- destruct IH as(Mw&Prev).
pose proof(YerV en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfF journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r;split;[exact(YI _ _ _ _ B Mw)|].
exact(YAX en w u bs tx msg Prev(YiY5 w u bs pl rows n bo arr tx log buf address msg fence first prior wv Mw Live Guard Nz B)).
Qed.
Lemma YiY7 {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped x ->YbX bs tx log bo arr floor ->Yaw x ->YfZ bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(QdE.epilogue_call,x)=(None,ep) ->YrU x ep bs tx msg.
Proof.
intros M Bounds Links H Run.
destruct(YeYE x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(Yz0 x ep bs tx msg Eq). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
refine(YAX x e ep bs tx msg(Yz0 x e bs tx msg Fe) (YAX e last ep bs tx msg _(Yz0 last ep bs tx msg Fl))).
exact(YiY6 e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Fe Links)Bounds(YeY8 x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W).
Qed.
End QcWh.
Module QcWi.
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
Import QbRb QbQu QJD Qui Q97 Qb0 QxK QbE QaP Qos QLb QX4 Qcn QAc QaC QkL QcI Qas QdE Qdv Qcu Qc5 Qao QfB QaG QQ Qbz QJ Qab QcWd Qpb Qlq QcQk Q5P QcQB QYO Qf1 QeC QN Qa3 Qsf Q1q QfJ Qbgc QpV Qiv QcWg QcWh QXd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Section ParkedReturn.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let builder:=BuilderKeyBuffer buf.
Definition YiY8(s:state 64 F):Prop:=Yfj bs pl rows n bo arr tx log builder msg fence first s/\ exists child rec parent previous kind message,Ya7 s child rec/\Yjk s rec parent previous kind message/\ w2n child+280<=w2n parent/\YWm s parent/\YH parent/\ scratchStart<=w2n previous/\w2n previous+104<=w2n parent/\ Yae s parent/\holds(suspended_output parent rec)(memory s) /\ Ycx s bs tx msg fence first[(parent,previous)] /\YcF s parent previous/\ Yko s bs tx msg fence first parent.
End ParkedReturn.
Theorem YiY9(start x mid ep en:T)child rec parent prev rest kind message bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->YbZ start x ->YsA x en child rec parent prev kind message rest ->payment_packet start bs tx msg fence first x ->receipt_journal x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YbX bs tx log bo arr floor ->YfZ bs pl rows n bo arr tx log buf msg fence first x((child,rec)::(parent,prev)::rest) ->Yj mid=Yj x ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->Yj en=Yj ep ->holds(suspended_output parent rec)(memory x) ->YTd en[(parent,prev)]bs pl rows n bo arr tx log buf msg fence first/\ YiY8 bs pl rows n bo arr tx log buf msg fence first en.
Proof.
intros M Bank(Chain&_&_&Fc&Rlo&Ord&Ahead&Fr&Room&_&_&Lk) (Full&Floor&Own&Order) (Tables&_&_&_&Warm&Core&Links&_)Geo Storage Mid Call End Out.
set(builder:=BuilderKeyBuffer buf)in*.
assert(MidM:mapped mid)by(change(mapped(Yj mid));now rewrite Mid).
pose proof(YiY7 mid ep bs pl rows n bo arr tx log buf msg fence first _ floor MidM Geo(Ycc x mid Mid Links) (Ygs _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Mid Storage)Call)as Rep.
pose proof(YAX x mid en bs tx msg(Yz0 x mid _ _ _ Mid) (YAX mid ep en bs tx msg Rep(Yz0 ep en _ _ _ End)))as Replay.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_&_&ActiveBuf&fp&Fm&Buf).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Above:w2n child+280<=w2n parent)by lia.
assert(Low:scratchStart<=w2n prev)by lia.
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ymd _ _ _ _ _ N p r(or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
assert(Ready:YTd x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_&_&_&address&lo&prior&Low0&State&Floor0&Gap).
pose proof(proj2(proj1(Yg6 start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
refine(YiNK x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+refine(YfGw _ _ _ _ _ _ _ _ All _);intros p I;now right.
+intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_&p&r&I&Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
split.
{ assert(All:YTd en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ refine(Yi22 x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)]. }
destruct All as(Live&Sep);split;[exact Live|].
intros p q[Hit|[]];exact(Sep p q(or_introl Hit)). }
destruct(YiJj start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun _ _ _ _ _ _=>Ready))as(_&_&Pres&_&High&Transfer).
assert(Resources:Y8D en parent prev rest bs tx msg fence first).
{ refine(YiIg x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&MorePackets&_) &_) &_);exact MorePackets. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Yop x en parent prev Before D0 G0 W0)as Packet.
destruct Resources as(C0&Logs).
assert(C:Ycx en bs tx msg fence first[(parent,prev)]).
{ refine(YfGw _ _ _ _ _ _ _ _ C0 _);intros p[Hit|[]];left;exact Hit. }
pose proof(YfEA start x child rec parent prev rest(proj1 Full)Chain)as Bk.
pose proof(proj1 Ex)as(Act&Cur& (ew&Empty) &Pl).
pose proof(proj1(YfSJ x x child parent prev rest Pl ltac:(lia)Bk(fun _ _=>eq_refl)(fun _ _=>eq_refl)))as PlP.
pose proof(YfzE x fp child rec parent prev rest Fm Buf)as PB.
pose proof High as(Hi&Keys&_).
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals en)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fc as(_&Roof&_);lia).
assert(St:Ya7 en child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Yg8H x en child rec Hi Keys4 Fc Rlo Top Pl). }
assert(Jx:Yfj bs pl rows n bo arr tx log builder msg fence first x).
{ split;[exact(YgQ x _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)|].
split;[exact Warm|exists child,rec;exact(conj Fc(conj Ord(conj(proj1 Ex)ActiveBuf)))]. }
destruct(Replay(YRL x bs pl rows n bo arr tx log builder msg fence first Jx))as(Reads&Cells).
assert(Active:Ybh x child msg).
{ destruct Jx as(_& (ev0&r0&a&b&_&_&_& (Ev&_) &_&_&ChildLinks) &_).
unfold YF in Ev,Act;rewrite Act in Ev;now injection Ev as<-. }
split.
- exact(YiY4 en child rec bs pl rows n bo arr tx log builder msg fence first(Pres(YS bs pl rows n bo arr tx log builder fence first)Tables)Reads Fc Rlo Ord St(Yg8I x en child rec Hi Keys4 Fc Rlo Top ActiveBuf) (Yg8L x en child msg Fc High Cells Active)).
- exists child,rec,parent,prev,kind,message.
refine(conj St(conj Lk(conj Above(conj _(conj Fr(conj Low(conj Room(conj _(conj _(conj C(conj Packet Logs))))))))))).
+apply Ydeu;exact(Yg8H x en parent rec Hi Keys4 Fr Rlo Top PlP).
+exact(Yg8I x en parent rec Hi Keys4 Fr Rlo Top PB).
+exact(Yg8J x en parent rec Hi Fr Rlo Top Out).
Qed.
Lemma YiYA {F}(en:state 64 F)bs pl rows n bo arr tx log builder msg fence first parent prev:YH parent ->YcF en parent prev ->Ycx en bs tx msg fence first[(parent,prev)] ->Yko en bs tx msg fence first parent ->YJ8 en parent bs pl rows n bo arr tx log builder msg fence first/\Yvl en parent fence.
Proof.
intros Fr Packet C Logs.
pose proof C as(owns& (hp&os&fs&ws&_&_&Limit&_&_&FM&MF&FH&_) &_).
assert(FS:w2n fence<=scratchStart)by(change(w2n hp<=scratchStart)in Limit;lia).
exact(Yfz2 en bs pl rows n bo arr tx log builder msg fence first parent prev Fr Packet FM FS Logs).
Qed.
End QcWi.
Module QcWj.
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
Import QbsK Qbgc Q9e Qbis QXd Q97 Qb2 Qas QZ Qcu QfB QaG QbE QqO QQ QLb QbRf QP8 QbAM QX4 Qab QcSH QcSI QsB QeC QN Qds Qa3 Qf3 QdS QcSG QcWi Qyh QuO QzF Qao QsL QU Qbu QSd Qos Qcn QaP QAc QXw Qbc6 QbsY QbsL QeY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiYB(s:S)bs pl rows n bo arr tx log buf msg fence first child rec parent previous:=let builder:=BuilderKeyBuffer buf in YeZ s bs pl rows n bo arr tx log builder msg fence first/\ Ya7 s child rec/\w2n child+280<=w2n previous/\ YWm s parent/\YH parent/\ scratchStart<=w2n previous/\w2n previous+104<=w2n parent/\ Yae s parent/\holds(suspended_output parent rec)(memory s) /\ Ycx s bs tx msg fence first[(parent,previous)] /\YcF s parent previous/\ YJ8 s parent bs pl rows n bo arr tx log builder msg fence first/\Yvl s parent fence.
Lemma YiYC(s u v:S)bs pl rows n bo arr tx log buf msg fence first child rec parent previous arm o:YiYB s bs pl rows n bo arr tx log buf msg fence first child rec parent previous -> ((arm=Yki \/arm=YlU) ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s) ->Yl3 s parent previous ->mapped u ->Ya u(strlit "child")child ->Yj u=Yj(YfO s parent previous) -> (arm=Yki \/arm=YlU \/arm=YAw) ->evaluate(arm,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->spendable v parent<=spendable s parent+spendable s child/\ ((arm=Yki \/arm=YlU) ->Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) ->o=None ->YxU v scratchStart(w2n previous)).
Proof.
intros(Handles&Stack&Ahead&Saved&Fr&Low&Gap&Buf&SO&Chain&Pk&Logs&Floor)Joint Bank Mu Ch Frame Cases Arm Ok.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Above:w2n child+280<=w2n parent)by lia.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Iu:Yew u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRX s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved Handles)). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGl;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as Lu.
assert(Site:QbAM.Yf72 u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm Layout.
refine(Yfz1 u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Lu Fu hp old fresh warm Layout(fun _=>False)_ _ _ _ _).
- intros q Hit;left;now left.
- intros q[].
- intros l d k T U0 V0 W X q[].
- intros base len Seg q[]. }
assert(BankU:Yl3 u parent previous).
{ apply(YAp s u parent previous);[intros;unfold Yl;now rewrite Mem|exact Bank]. }
split.
2:{ intros Which Off Size Eq;subst o;exact(YiNB s u v child parent previous rec arm bs pl rows n bo arr tx log buf msg fence first(Joint Which) (proj1 Stack)Fr Low Gap Mu Ch Iu Bu SO View Above Site Off Size Which Arm Ahead Buf). }
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
replace(spendable s parent+spendable s child)with(spendable u parent+spendable u child)by(unfold spendable,Ybn,Yl;now rewrite Mem).
destruct Cases as[->|[->| ->]].
+exact(YiNA s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first(Joint(or_introl eq_refl)) (proj1 Stack)Fr Low Gap Mu Ch Iu Bu BankU Zero View Arm Ok Above).
+exact(YiNC u v child parent previous o YuW bs pl rows n bo arr tx log buf msg fence first Mu Fr Low Gap Above Ch Iu BankU(or_introl(conj eq_refl Zero))Cu Pu Lu Fu Site Arm Ok).
+rewrite create_success_structure in Arm.
exact(YiNC u v child parent previous o YJR bs pl rows n bo arr tx log buf msg fence first Mu Fr Low Gap Above Ch Iu BankU(or_intror eq_refl)Cu Pu Lu Fu Site Arm Ok).
Qed.
Theorem YiYD(before s t:S)bs pl rows n bo arr tx log buf msg fence first child rec parent previous kind message rest result:YsA before s child rec parent previous kind message rest ->kind<>n2w 2 ->Yl3 s parent previous ->mapped s ->YiY8 bs pl rows n bo arr tx log buf msg fence first s -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(finish_body,s)=(Some result,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Ready Flow Run.
pose proof Head as(C&L&_&_&_&_&Ahead&_&_&A&R&EnLink).
set(builder:=BuilderKeyBuffer buf)in*.
destruct Ready as(Joint&e&r&p0&prev&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Buf&SO&Chain&Pk&Reserve).
destruct(YiYA s bs pl rows n bo arr tx log builder msg fence first p0 prev Fr Pk Chain Reserve)as(Logs&Floor).
pose proof Stack as(Ev0&Cur0&_);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&P16&P40).
pose proof EnLink as(L0&L8&L16&L40).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
rewrite L16 in P16;injection P16 as<-;rewrite L40 in P40;injection P40 as<-.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Y s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)EnLink Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(Credit:=fun z:S=>spendable z parent<=spendable s parent+spendable s child).
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
change(Credit(Yj t));rewrite<-End;change(Credit last).
refine(Yh71 parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
- intros x y Same;unfold Credit,spendable,Ybn;rewrite !Same by(cbn;tauto);auto.
- intros p v o Which J Arm Ok.
destruct(YiYC s u v bs pl rows n bo arr tx log buf msg fence first child rec parent previous p o(conj(proj1 Joint)(conj Stack(conj Ahead(conj Saved(conj Fr(conj Low(conj Gap(conj Buf(conj SO(conj Chain(conj Pk(conj Logs Floor)))))))))))) (fun _=>Joint)Bank Mu Ch Frame ltac:(tauto)Arm Ok)as(Pay&Range).
exact(conj Pay(Range Which Off Size)).
Qed.
End QcWj.
Module Q63.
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
Import Qlz Qbgh Qbj9 Qb3 QbjC Qbzi QZ QT QU Qcu Qaa Qao QbAb QaG QQ QJ Qaj QFe QcQQ QeC Qma Qnl QN Qat Qbs Qco Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Q34 QMD QlS.
Import ListNotations.
Definition YiYE(en mid:T)child(rec parent prev:word 64)rest bs tx msg fence first:= (forall a,w2n rec<=w2n a ->YgkG child a ->memory mid a=memory en a) /\ (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)k=FLOOKUP(globals en)k) /\ Yfm en mid bs tx msg fence first/\ (forall p r,List.In(p,r)((parent,prev)::rest) ->YhKe en mid p).
Definition YiYF(en mid:T)child(rec:word 64)message bs tx msg fence first(frames:list(word 64*word 64)):=forall x y rv hp len key,reached Qcu.finish_body en(Yh guestFn_set_code)x ->table_heap_frame en x hp(Yab hp(len+n2w 8)%w) ->mapped x ->YF x child ->FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=FLOOKUP(globals en)(strlit "frame_mem_ptr") ->FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") ->Yl x child 160=panSem.Word(n2w 0) ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yl x message 32=panSem.Word key -> (w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->Ycb en x bs tx msg fence first ->Yaw x ->YYJ bs tx msg fence first x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->Yx mid=Yx y ->memaddrs mid=memaddrs y ->be mid=be y -> (forall a,w2n rec<=w2n a ->YgkG child a ->memory y a=memory x a) /\ (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\ Yfm x y bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->forall b len,YeO en p b len ->forall a,YC b len a ->memory y a=memory x a).
Lemma YiYG(en mid:T)child(rec parent prev:word 64)rest message bs tx msg fence first:scratchStart<=w2n rec ->mapped en ->YF en child ->YH child ->Ycx en bs tx msg fence first((parent,prev)::rest) ->Yaw en ->returned_deposit en en mid child message -> (exists target,Yl en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\YhQ en bs tx msg fence first target) ->YiYF en mid child rec message bs tx msg fence first((parent,prev)::rest) ->YiYE en mid child rec parent prev rest bs tx msg fence first.
Proof.
intros Low M A Fr(owns&R&Seg)Links Ret(target&Read&Above0&Held)Publish.
pose proof R as(hp&os&fs&ws&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Ygpu en en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZH en c x child _ _ Fr Fee Heap)as Step.
destruct(Ygpq en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia. }
assert(Pass:Ycb en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y8P en x bs tx msg fence first _ _ Q Q(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32).
{ intro Above;unfold Yl;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yo child i)in Eq by lia;lia. }
assert(Tgt:YYJ bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.
destruct(Yi0W en bs tx msg fence first key Held)as(wide&T&Query).
exists key,wide;exact(conj Addr(conj(Pass wide T)Query)). }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto)) (proj2 Safe(strlit "frame_mem_ptr")ltac:(cbn;tauto))ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)Zero Code Len Addr Cell Msg Small Bound Pass(YuA en x bs tx msg fence first owns _ _ R Step Links)Tgt Body MG D B)as(Wy&Ky&Reg&Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split;[intros q Above Off;rewrite Mem,(Wy q Above Off);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1&R1&Sub).
exists Q1;split;[|exact Sub].
exact(Yje y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_&_&End).
destruct Cell0;lia.
Qed.
End Q63.
Module QcWk.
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
Import QbsK Qbgc Q9e Qbis QXd Qas QZ Qcu QfB QaG QbE QQ QLb QbRf QP8 Qab QeC QN Qa3 Qf3 QcWi QuO QzF Qao QsL QU Qbu Qos Qcn QaP QAc QXw QbsY QbsL QJ QcWj Qbgd QjD QcQc QbM Qac QbQu Q62 QJD Qui Qb0 Qaa QaC QcWg QcQ2 Q63 QcQQ QcQT Q8s QcQ3 Qay Qco QeY QT1 Qiv QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiYH(s mid:S)bs tx msg child:=YrU s mid bs tx msg \/ (Yl mid child 160=panSem.Word(n2w 0) /\Yaw mid/\w2n(YD bs)+59<=w2n tx).
Definition YiYI(s:S)bs tx msg fence first child rec parent prev message cut:=forall sn mid,reached Qcu.finish_body s YcE sn ->Yj sn=Yj s ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->cut<=clock mid ->YiYE s mid child rec parent prev[]bs tx msg fence first/\ YiYH s mid bs tx msg child/\ spendable mid parent+spendable mid child<=spendable s parent+spendable s child.
Definition YiYJ(s:S)bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut:=forall sn mid,reached Qcu.finish_body s YcE sn ->Yj sn=Yj s ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->cut<=clock mid ->Yl mid rec 8=panSem.Word prev/\Yl3 mid parent prev/\ (Yl mid child 160<>panSem.Word(n2w 0) ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first mid) /\ YiYB mid bs pl rows n bo arr tx log buf msg fence first child rec parent prev/\ spendable mid parent+spendable mid child<=spendable s parent+spendable s child.
Lemma YiYK(before s:S)bs pl rows n bo arr tx log buf msg fence first child rec parent prev message rest cut:YsA before s child rec parent prev(n2w 2)message rest ->mapped s ->Yl3 s parent prev ->YiY8 bs pl rows n bo arr tx log buf msg fence first s ->YiYI s bs tx msg fence first child rec parent prev message cut ->YiYJ s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut.
Proof.
intros(_&_&_&Fc&Rlo&Rhi&Ahead&_&_&A&R&EnLink)M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Buf&SO&Chain&Full&Log)Effect sn mid Path Eq Knd Ch Msg Body Time.
destruct(Effect sn mid Path Eq Knd Ch Msg Body Time)as((Keep&Keys&Regions&Park) &Replay&Paid).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
pose proof(Y4z s mid bs tx msg fence first Regions)as Pres.
destruct(YiJE s sn mid M Eq Body)as(D&Mono).
assert(Packets:forall p r,List.In(p,r)[(parent,prev)] ->YH p/\w2n child+280<=w2n r/\YcF s p r).
{ intros p r[Hit|[]];injection Hit as<- <-;auto. }
destruct(YiJA s mid child parent prev[]bs tx msg fence first Packets(YiJ9 s mid child rec Fc ltac:(lia)Keep Keys)D Mono Regions Park)as((_& (_&_&K&_) &_) &_).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,List.In i[8;16;24;32;40;168;176;232] ->memory mid(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;destruct Fc as(L&H&_).
assert(B:i<=232)by(cbn in I;lia).
apply Keep;[rewrite Yo by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in I,J;rewrite !Yo in Q by lia;lia. }
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a ltac:(lia)(YMY child a Fc(or_intror L)))).
assert(St:Ya7 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- destruct Pl as(base&sp&cap&fp&top&W);exists base,sp,cap,fp,top;unfold Yl in W|-*.
rewrite(Field 8),(Field 16),(Field 232)by(cbn;tauto).
rewrite(Keys(strlit "scratch_ptr")), (Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact W. }
set(builder:=BuilderKeyBuffer buf)in*.
assert(Both:YeZ mid bs pl rows n bo arr tx log builder msg fence first/\ (Yl mid child 160<>panSem.Word(n2w 0) ->Yfj bs pl rows n bo arr tx log builder msg fence first mid)).
{ destruct Replay as[Replay|(Flag&Caller&Limit)].
2:{ pose proof(Pres(YS bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))as Tables.
split;[|intros NZ;exact(False_rect _(NZ Flag))].
split;[exact(YvB mid _ _ _ _ _ _ _ _ _ _ _ _ Tables Caller Limit)|split].
- exact(Yi23 mid bs pl rows n bo arr tx log builder msg fence first Tables(Build_record_table 152 20 24 4)(or_introl eq_refl)).
- exact(Yi23 mid bs pl rows n bo arr tx log builder msg fence first Tables(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
destruct(Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfj bs pl rows n bo arr tx log builder msg fence first mid).
{ refine(YiY4 mid child rec bs pl rows n bo arr tx log builder msg fence first(Pres(YS bs pl rows n bo arr tx log builder fence first) (proj1(proj1(proj1 Joint))))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
unfold Yae,Y8 in B|-*.
rewrite(Field 24),(Field 32),(Field 40)by(cbn;tauto).
rewrite Keys by(cbn;tauto);exact B.
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
unfold Ybh,Y8 in Links|-*;unfold Yl in Cells.
rewrite(Field 168),(Field 176)by(cbn;tauto);rewrite !Cells by auto;exact Links. }
exact(conj(proj1 Jm)(fun _=>Jm)). }
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
assert(Rec:forall i,i<=80 ->Yl mid rec i=Yl s rec i).
{ intros i I;unfold Yl;apply Keep.
- destruct Fc as(_&Roof&_);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia.
- apply(YMY child _ Fc);left;destruct Fc as(_&Roof&_).
assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(Out:holds(suspended_output parent rec)(memory mid)).
{ refine(holds_local _ _ _ _ SO);intros a[(i&I& ->)|(i&I& ->)].
- apply Slot;cbn in I;lia.
- apply Rec;cbn in I;lia. }
assert(Pack:Ycx mid bs tx msg fence first[(parent,prev)] /\YcF mid parent prev/\ Yko mid bs tx msg fence first parent).
{ destruct Chain as(owns&R0&Seg).
split.
- exists owns;split;[exact(Pres owns R0)|].
intros q u[Hit|[]]b len T;injection Hit as<- <-.
exact(Seg parent prev(or_introl eq_refl)b len(YfGp s mid parent prev b len Full K T)).
- split;[exact(Yop s mid parent prev Full D Mono K)|].
intros l data cap Pub Data Cap Small Heap.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yl s parent 88=panSem.Word l).
{ rewrite<-Pub;unfold Yl;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yl mid l i=Yl s l i).
{ intros i I;unfold Yl;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B&X&T&O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
}
destruct Pack as(Cm&Pm&Lm).
destruct(YiYA mid bs pl rows n bo arr tx log builder msg fence first parent prev Fr Pm Cm Lm)as(Own&Floor).
split;[rewrite Rec by lia;exact L8|].
split;[apply(YAp s mid parent prev);[intros i I;apply Slot;cbn in I;lia|exact Bank]|].
split;[exact(proj2 Both)|split;[|exact Paid]].
refine(conj(proj1 Both)(conj St(conj Ahead(conj Placed(conj Fr(conj Low(conj Gap(conj _(conj Out(conj Cm(conj Pm(conj Own Floor)))))))))))).
unfold Yae,Y8 in Buf|-*;unfold Yl in Slot.
rewrite(Slot 24),(Slot 32),(Slot 40)by lia;rewrite Keys by(cbn;tauto);exact Buf.
Qed.
Theorem YiYL(before s t:S)bs pl rows n bo arr tx log buf msg fence first child rec parent prev message rest result cut:YsA before s child rec parent prev(n2w 2)message rest ->mapped s ->YiYJ s bs pl rows n bo arr tx log buf msg fence first child rec parent prev message cut -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcu.finish_body,s)=(Some result,t) ->cut<=clock t ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros(_&_&_&_&_&_&_&Fr&Gap&A&C&Link)M Deposit Flow Run Time.
destruct(creation_cut s t child rec parent prev message result(proj1 M)Flow C A Link Run)as(sn&mid&Path&Eq&K&Ch&Msg&Body&Resume).
destruct(Deposit sn mid Path Eq K Ch Msg Body(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Path Run Body)))as(Slot&Bank&Joint&Ready&Paid).
destruct(Resume Slot)as(u&last&Visit&Ev&Cur&Name&Kind&_&Switch&Dispatch&End&_).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Visit).
pose proof Ready as(_& (_&_& (empty&Empty) &_) &_).
pose proof(YiJU mid u parent prev empty Switch Empty)as Eu.
set(Credit:=fun z:S=>spendable z parent<=spendable mid parent+spendable mid child).
assert(Frame:forall x y:S,(forall i,List.In i[32;64;192] ->Yl y parent i=Yl x parent i) ->Credit x ->Credit y).
{ intros x y Same;unfold Credit,spendable,Ybn;rewrite !Same by(cbn;tauto);auto. }
refine(N.le_trans _ _ _ _ Paid).
change(Credit(Yj t));rewrite<-End;change(Credit last).
destruct(classic(Yl u child 160=panSem.Word(n2w 0)))as[Flag|Flag].
- refine(Yh7R parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child _ Arm Ok.
exact(proj1(YiYC mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev YAw o Ready ltac:(intros[H|H];discriminate H)Bank ltac:(change(mapped(Yj x));now rewrite Same)Child(eq_trans Same Switch) (or_intror(or_intror eq_refl))Arm Ok)).
- refine(Yh72 parent prev Gap Credit Frame u last child empty result Mu Kind Name Eu Flag Fr Ev _ Flow Dispatch).
intros x y o Same Child Arm Ok.
exact(proj1(YiYC mid x y bs pl rows n bo arr tx log buf msg fence first child rec parent prev Yki o Ready(fun _=>Joint ltac:(unfold Yl in Flag|-*;rewrite(f_equal memory Switch:memory u=memory mid)in Flag;exact Flag))Bank ltac:(change(mapped(Yj x));now rewrite Same)Child(eq_trans Same Switch) (or_introl eq_refl)Arm Ok)).
Qed.
End QcWk.
Module QcWl.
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
Import QaC QkL QbsG QcI Qas QZ QdE QU Qdv Qe0 QjD Qcu Qc5 Qao QfB QbN QaG QaU QQ Qbz QtH QJ Qab QcWd QcWf Qpb Qlq QcQk Q5P QcQB QYO Qf1 QeC QaQ QN Qa3 Qsf Qco Qad Q1q Qej.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qaa QcQT.
Import Q63.
Import QfJ QbXI Qui QjD Qb98 QcQk.
Import QaQ Qat.
Import Qbgf Q34 Qb97 Q5m Q62 Qb3 Qas QZ QT QU QPW Qdv Q7N QDO QW4 QAI Qao QaG Qsy Qng QQ Qab QcQQ QcQj QcQl QeC Qma QjN QN Qco QcQn Qbgg Qbgh.
Lemma YiYM(origin x y:T)bs pl rows n bo arr tx log buf msg fence first floor(frames:list(word 64*word 64)):mapped x ->Yaw x ->YbX bs tx log bo arr floor ->forall address,YsU x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first -> (forall p r,List.In(p,r)frames ->forall b len,YeO origin p b len ->YGJ x tx log b len) -> (exists owns,Y7 x bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YeO origin p b len ->owns b len) -> (exists e last,Yj e=Yj x/\witer journal_guard journal_body e last/\Yj y=Yj last) ->YkQ x y/\Ycb x y bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->forall b len,YeO origin p b len ->forall q,YC b len q ->memory y q=memory x q).
Proof.
intros M Links Bounds address Live Sep Res(e&last&Xe&W&Ye).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Xe).
pose proof(YeY8 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
destruct(YMS e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Xe Links)Bounds Le W)as(_&_&High&Move&Groups).
split;[exact(Ypz x e y(Ynr x e Xe)(Ypz e last y High(Ynr last y Ye))) |split].
- intros O U.
exact(Ya4 last y _ _ _ _ _ Ye O(Move O(Ya4 x e _ _ _ _ _ Xe O U))).
- exact(YiJk origin x e last y bs pl rows n bo arr tx log buf address msg fence first frames Xe Ye Live Res Groups Sep).
Qed.
Lemma YiYN(x sn y:T)child(rec parent prev:word 64)rest bs pl rows n bo arr tx log buf msg fence first floor:mapped x ->scratchStart<=w2n rec ->Yaw x ->YbX bs tx log bo arr floor ->Ycx x bs tx msg fence first((parent,prev)::rest) ->YTd x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->Yj sn=Yj x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Yl x child 160<>panSem.Word(n2w 0) ->evaluate(YcE,sn)=(None,y) ->YiYE x y child rec parent prev rest bs tx msg fence first.
Proof.
intros M Low Links Bounds(owns&R&Seg) ((address&Live) &Sep)Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
assert(Err:Yl sn child 160<>panSem.Word(n2w 0))by(unfold Yl;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YgN3 sn y child Ms K C Err Run)as(e&last&Fe&W&Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(YiYM x x y bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)M Links Bounds address Live Sep(ex_intro _ owns(conj R(fun p r I b len Part=>proj1(Seg p r I b len Part)))) (ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as((Words&Keys&_) &Move&Park).
split;[intros q Q _;apply Words;change(w2n Yy)with scratchStart;lia|].
split;[exact Keys|split;[intros O U;exists O;split;[exact(Move O U)|intros;assumption]|exact Park]].
Qed.
Theorem YiYO(s en z h last t:T)child(rec parent prev:word 64)rest err empty bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yaw s ->YbX bs tx log bo arr floor ->scratchStart<=w2n rec ->Ycx s bs tx msg fence first((parent,prev)::rest) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj t=Yj last ->YTd s((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->YiYE s t child rec parent prev rest bs tx msg fence first.
Proof.
intros M Fr Act Empty Links Bounds Low(owns&R&Seg)Pre Run Caught Err Handler End((address&Live) &Sep).
destruct(YgkN s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJh s h child bs tx msg fence first owns Fr Fee R)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YM6 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YiJo s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fr Fee Bounds Live)as(L&MoveSep).
destruct(YiYM s h u bs pl rows n bo arr tx log buf msg fence first floor((parent,prev)::rest)Mh(Lh Links)Bounds address L(fun p r I b len Part=>MoveSep b len(Sep p r I b len Part)) (ex_intro _ owns(conj Rh(fun p r I b len Part=>proj1(Seg p r I b len Part)))) (YgkO h u Mh Restore))as(High&Move&Park).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymy _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YgkL u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOT u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
destruct(YiJh u t child bs tx msg fence first owns Fr Change(Move owns Rh))as(_&Final&_&Ct).
destruct(YgkU s h u t child Fee High Change)as(Words&K0).
split;[intros q Q;apply Words;change(w2n Yy)with scratchStart;lia|].
split;[exact K0|split].
- intros O Q;exists O;split;[|intros;assumption].
exact(proj1(YiJh u t child bs tx msg fence first O Fr Change(Move O(proj1(YiJh s h child bs tx msg fence first O Fr Fee Q))))).
- intros p r I b len Part q Cell;pose proof(proj1(Seg p r I b len Part))as O.
now rewrite(Final b len O q Cell),(Park p r I b len Part q Cell),(First b len O q Cell).
Qed.
Import QcKF.
Theorem YiYP(start x mid ep en z:T)child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower result:Yi0d en bs tx msg fence first ->Yaw en ->mapped x ->YbZ start x ->YaH x child rec((parent,prev)::rest) ->payment_packet start bs tx msg fence first x ->Yaw x ->YbX bs tx log bo arr floor ->YfZ bs pl rows n bo arr tx log buf msg fence first x((child,rec)::(parent,prev)::rest) ->Yj mid=Yj x ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->Yj en=Yj ep ->mapped en ->Y7 en bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->evaluate(Qcu.finish_body,en)=(result,z) ->Yah result -> (forall message,Yjk en rec parent prev(n2w 2)message ->forall sn mid,reached Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->Qbgh.returned_deposit en en mid child message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child -> (exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->Ycx en bs tx msg fence first((parent,prev)::rest) ->YTd en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->YiYF en mid child rec message bs tx msg fence first((parent,prev)::rest)) ->YiXz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Frames LinksEn M Bank Chain(Full&Floor&Own&Order)Links Geo Storage Mid Call End Me Tables Cover Run Flow Create.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymx _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
pose proof(Ymd _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof(proj1(proj1(proj1(YaL _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaL _ _ _ Sub)))). }
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ymd _ _ _ _ _ N p r(or_intror Old))). }
destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
assert(Ready:YTd x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ destruct Storage as(_&_&_&address&lo&prior&Low&State&Floor0&Gap).
pose proof(proj2(proj1(Yg6 start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
refine(YiNK x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor0 _ _).
+refine(YfGw _ _ _ _ _ _ _ _ All _);intros p I;now right.
+intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_&p&r&I&Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
destruct(YiJj start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun _ _ _ _ _ _=>Ready))as(_&_&_&_&High&Transfer).
assert(Resources:Y8D en parent prev rest bs tx msg fence first).
{ refine(YiIg x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ _ High Transfer).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- destruct(proj2 Full _ _ _ Chain)as((_&_& (_&MorePackets&_) &_) &_);exact MorePackets. }
pose proof Transfer as(_& (D0&G0&W0&_) &_).
pose proof(Yop x en parent prev Before D0 G0 W0)as Packet.
pose proof(YfEA start x child rec parent prev rest(proj1 Full)Chain)as Bk.
assert(Keep:forall i,i<=232 ->Yl en parent i=Yl x parent i).
{ intros i I;apply(proj1 High);change(w2n Yy)with scratchStart.
rewrite frame_offset by(first[exact Fr|lia]);pose proof(proj1 Fr);lia. }
assert(Parked:Yg8 en parent).
{ refine(proj1(YfSJ x en child parent prev rest(proj2(proj2(proj2(proj1 Ex))))ltac:(lia)Bk _ _)).
- intros i I;apply Keep;cbn in I;lia.
- intros key I;apply(proj1(proj2 High));cbn in I|-*;tauto. }
pose proof(proj1(Yh6r start x en child rec _ Bank Chain(YcS _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
pose proof(proj1(proj1(YaL _ _ _ N)))as Fc.
refine(YiY3 en z child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower result Me Ce(ex_intro _ empty WordEn)Fc ltac:(lia)Parked Packet Resources Tables Cover Run Flow _).
intros message Link sn t Path Frame Kind Kid Msg Pre.
assert(Journal:YTd en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ refine(Yi22 x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor M Chain Own _ Packets Links Geo Mid Call End Ready).
intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)]. }
assert(Done:YiYE en t child rec parent prev rest bs tx msg fence first).
{ destruct(classical_dec(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
- assert(Z:Yl sn child 160=panSem.Word(n2w 0))by(unfold Yl;now rewrite(f_equal memory Frame:memory sn=memory en)).
destruct(YgkW Qcu.finish_body en sn t child message Path(proj1 Me)Kind Kid Msg Z Pre)as(d&done&At&Kid0&Name&F&Branch).
destruct Branch as[(rv&Body&Last)|(err&h&last&Body&Hit&Err&Caught&Handler&Last)].
+assert(Ret:Qbgh.returned_deposit en en t child message).
{ split;[exact Zero|exists d,done,rv;exact(conj At(conj Kid0(conj Name(conj(eq_trans F Frame)(conj Body Last))))) ]. }
pose proof(proj1(proj2 Ex))as(base&cap&top&_&_&Cursor&Limit&_).
refine(YiYG en t child rec parent prev rest message bs tx msg fence first(YcS _ _ _ Ex)Me(proj1 Ce)Fc(proj1 Resources)LinksEn Ret _ _).
{ destruct Frames as(kid&slot&par&Active&Current&_&_&_&kind&pm&Tag&Msg0&Target).
unfold YF in Active;rewrite(proj1 Ce)in Active;injection Active as<-.
rewrite(proj1(proj2 Ce))in Current;injection Current as<-.
rewrite(proj1(proj2(proj2 Link)))in Tag;injection Tag as<-.
rewrite(proj2(proj2(proj2 Link)))in Msg0;injection Msg0 as<-.
exact(Target eq_refl Zero). }
refine(Create message Link sn t Path Frame Kind Kid Msg Pre Ret Fc(YcS _ _ _ Ex) (proj1(proj2(proj1(YaL _ _ _ N))))_(proj1 Resources)Journal).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Cursor|exact Limit].
+exact(YiYO en d done h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor Me Fc(proj1 Ce)WordEn LinksEn Geo(YcS _ _ _ Ex) (proj1 Resources) (eq_trans F Frame)Body Caught Err Handler Last Journal).
- exact(YiYN en sn t child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor Me(YcS _ _ _ Ex)LinksEn Geo(proj1 Resources)Journal Frame Kind Kid Fail Pre). }
destruct Done as(Words&Keys&Pass&Park).
pose proof(proj1(proj2(proj1(YaL _ _ _ N))))as Gap.
pose proof(YiJ9 en t child rec Fc ltac:(lia)Words Keys)as Protected.
destruct(YiJE en sn t Me Frame Pre)as(Dom&Grow).
split.
- rewrite<-(proj1(proj2 Link));unfold Yl.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
pose proof(proj1(proj2 Fc))as Roof.
apply Words;[rewrite Yo by lia;lia|].
apply YMY;[exact Fc|left;rewrite Yo by lia;lia].
- exact(conj Protected(YiJA en t child parent prev rest bs tx msg fence first(YiJB x en root stack child rec parent prev rest bs tx msg fence first N Packets High Transfer)Protected Dom Grow Pass Park)).
Qed.
End QcWl.
Module QcWm.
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
Import QaC QfJ Qbgf QbXI Qbgg Qbgh Q34 QbsO QbsP Q5m Q62 Qb3 Qui Qas QZ QT QU QPW Qdv Q7N QDO QW4 QjD Qcu QAI Qaa Qao Qxn QbN QaG Qsy Qng QQ Qbm QJ Qab Qaj QcWk Q63 QcWl QcWh Qb98 Q5P QcQj QcQn QeC QjN QN Qa3 Qf3 Qco.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiYQ(x y:T)bs pl rows n bo arr tx log buf msg fence first floor address:mapped x ->Yaw x ->YbX bs tx log bo arr floor ->YsU x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first -> (exists e last,Yj e=Yj x/\witer journal_guard journal_body e last/\Yj y=Yj last) ->YrU x y bs tx msg/\YkQ x y/\Ycb x y bs tx msg fence first.
Proof.
intros M Links Bounds Live(e&last&Xe&W&Ye).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Xe).
pose proof(YeY8 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xe Live)as Le.
pose proof(Ycc x e Xe Links)as L.
split.
- exact(YAX x e y bs tx msg(Yz0 x e bs tx msg Xe) (YAX e last y bs tx msg(YiY6 e last bs pl rows n bo arr tx log buf address msg fence first floor Me L Bounds Le W) (Yz0 last y bs tx msg Ye))).
- destruct(YMS e last bs pl rows n bo arr tx log buf address msg fence first floor Me L Bounds Le W)as(_&_&High&Move&_).
split;[exact(Ypz x e y(Ynr x e Xe)(Ypz e last y High(Ynr last y Ye)))|].
intros O U.
exact(Ya4 last y _ _ _ _ _ Ye O(Move O(Ya4 x e _ _ _ _ _ Xe O U))).
Qed.
Lemma YiYR(x y:T)child:YH child ->YkQ x y ->spendable y child=spendable x child.
Proof.
intros(L&Roof&_) (High&_).
change(w2n child+280<=2965299200)in Roof.
change(forall a,scratchStart<=w2n a ->memory y a=memory x a)in High.
unfold spendable,Ybn,Yl;rewrite !High by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
Lemma YiYS(x sn y:T)child(rec parent prev:word 64)rest bs pl rows n bo arr tx log buf msg fence first floor:YH child ->mapped x ->scratchStart<=w2n rec ->Yaw x ->YbX bs tx log bo arr floor ->Ycx x bs tx msg fence first((parent,prev)::rest) ->YTd x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->Yj sn=Yj x ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Yl x child 160<>panSem.Word(n2w 0) ->evaluate(YcE,sn)=(None,y) ->YiYE x y child rec parent prev rest bs tx msg fence first/\ YrU x y bs tx msg/\spendable y child<=spendable x child.
Proof.
intros Fr M Low Links Bounds Chain Park Eq K C NZ Run.
split;[exact(YiYN x sn y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Low Links Bounds Chain Park Eq K C NZ Run)|].
destruct Park as((address&Live) &_).
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
assert(Err:Yl sn child 160<>panSem.Word(n2w 0))by(unfold Yl;now rewrite(f_equal memory Eq:memory sn=memory x)).
destruct(YgN3 sn y child Ms K C Err Run)as(e&last&Fe&W&Ye).
pose proof(eq_trans Fe Eq)as Xe.
destruct(YiYQ x y bs pl rows n bo arr tx log buf msg fence first floor address M Links Bounds Live(ex_intro _ e(ex_intro _ last(conj Xe(conj W Ye)))))as(Replay&High&_).
split;[exact Replay|rewrite(YiYR x y child Fr High);reflexivity].
Qed.
Theorem YiYT(s en z h last t:T)child(rec parent prev:word 64)rest tail err empty bs pl rows n bo arr tx log buf msg fence first floor:mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yaw s ->YbX bs tx log bo arr floor ->scratchStart<=w2n rec ->Ycx s bs tx msg fence first((parent,prev)::rest) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj t=Yj last ->YTd s((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first ->YaH s child rec tail ->YjY child rec tail ->YiYE s t child rec parent prev rest bs tx msg fence first/\ YrU s t bs tx msg/\spendable t child<=spendable s child.
Proof.
intros M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park Chain Geo.
split;[exact(YiYO s en z h last t child rec parent prev rest err empty bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Empty Links Bounds Low Reserve Pre Run Caught Err Handler End Park)|].
destruct Reserve as(owns&Rt&Seg);destruct Park as((address&Live) &Sep).
destruct(YgkN s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJh s h child bs tx msg fence first owns Fr Fee Rt)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YM6 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YiJo s h child bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first floor Fr Fee Bounds Live)as(L&MoveSep).
destruct(YiYQ h u bs pl rows n bo arr tx log buf msg fence first floor address Mh(Lh Links)Bounds L(YgkO h u Mh Restore))as(Replay&High&Move).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymy _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YgkL u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOT u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
split.
{ set(builder:=BuilderKeyBuffer buf)in*.
pose proof Live as(_&_&_&_&_&_&_&Tables&_).
destruct(YgkT s h bs pl rows n bo arr tx log builder msg fence first child Fr Fee Tables)as(Pass&_&FirstReplay).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
destruct(YgkT u t bs pl rows n bo arr tx log builder msg fence first child Fr Change(Move O(Pass O Tables)))as(_&_&FinalReplay).
exact(YAX s h t bs tx msg FirstReplay(YAX h u t bs tx msg Replay FinalReplay)). }
pose proof(Yh7F u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
pose proof(YiYR h u child Fr High)as U.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Pre;exact M).
assert(Eq:Yx en=Yx s)by(change(Yx(Yj en)=Yx(Yj s));now rewrite Pre).
pose proof(proj1(Ytd s en child rec tail Eq Chain))as Ce.
pose proof(Yh7C en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(Yj t)child<=spendable(Yj s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(Yj h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.
Theorem YiYU(s:T)bs pl rows n bo arr tx log buf msg fence first floor child rec parent prev message tail empty cut:mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yaw s ->YbX bs tx log bo arr floor ->scratchStart<=w2n rec ->w2n child+280<=w2n parent ->YH parent ->Ycx s bs tx msg fence first[(parent,prev)] ->YTd s[(parent,prev)]bs pl rows n bo arr tx log buf msg fence first ->YaH s child rec tail ->YjY child rec tail -> (forall sn mid,reached Qcu.finish_body s YcE sn ->Yj sn=Yj s ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->cut<=clock mid ->returned_deposit s s mid child message ->YiYE s mid child rec parent prev[]bs tx msg fence first/\ YiYH s mid bs tx msg child/\spendable mid child<=spendable s child) ->YiYI s bs tx msg fence first child rec parent prev message cut.
Proof.
intros M Fr Act Empty Links Bounds Low Above Fp Reserve Park Chain Geo Normal sn mid Path Eq K Ch Msg Run Time.
enough(Step:YiYE s mid child rec parent prev[]bs tx msg fence first/\ YiYH s mid bs tx msg child/\spendable mid child<=spendable s child).
{ destruct Step as(Frame&Replay&Pay);refine(conj Frame(conj Replay _)).
apply N.add_le_mono;[|exact Pay].
assert(Keep:forall i,i<=192 ->Yl mid parent i=Yl s parent i).
{ intros i I;apply(proj1 Frame).
all:destruct Fp as(_&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- destruct Geo as(_&Gap&_);rewrite Yo by lia;lia.
- apply(YMY child _ Fr);right;rewrite Yo by lia;lia. }
unfold spendable,Ybn;rewrite !Keep by lia;reflexivity. }
destruct(classic(Yl s child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ destruct(YiYS s sn mid child rec parent prev[]bs pl rows n bo arr tx log buf msg fence first floor Fr M Low Links Bounds Reserve Park Eq K Ch Fail Run)as(F&Re&P);exact(conj F(conj(or_introl Re)P)). }
assert(Z:Yl sn child 160=panSem.Word(n2w 0))by(unfold Yl;now rewrite(f_equal memory Eq:memory sn=memory s)).
destruct(YgkW _ _ _ _ _ _ Path(proj1 M)K Ch Msg Z Run)as(d&done&Site&C&N&Same& [(rv&Body&End)|(err&h&last&Body&_&Err&H&Handler&End)]).
- apply(Normal sn mid Path Eq K Ch Msg Run Time);split;[exact Zero|].
exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Body End))))).
- destruct(YiYT s d done h last mid child rec parent prev[]tail err empty bs pl rows n bo arr tx log buf msg fence first floor M Fr Act Empty Links Bounds Low Reserve(eq_trans Same Eq)Body H Err Handler End Park Chain Geo)as(F&Re&P);exact(conj F(conj(or_introl Re)P)).
Qed.
End QcWm.
Module QcWn.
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
Import Qlz Qbsa Qbgh QbsG Qbj9 Qb3 Qui QXd QcI Qas QZ QT QU Qdv QjD Qcu Qaa Qao QaG QQ QJ Qab Qaj QcWk QcWm QcWi Q63 QMD QcKF QFe Q5P QeC Qma QaK Qnl QN Qat Qa3 Qf3 QlS Qbs Qco Qad Qay QcQE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiYV(en mid:T)child(rec:word 64)message bs tx msg fence first(frames:list(word 64*word 64)):=forall x y rv hp len key,reached Qcu.finish_body en(Yh guestFn_set_code)x ->table_heap_frame en x hp(Yab hp(len+n2w 8)%w) ->mapped x ->YF x child ->FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=FLOOKUP(globals en)(strlit "frame_mem_ptr") ->FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") ->FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") ->Yl x child 160=panSem.Word(n2w 0) ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yl x message 32=panSem.Word key -> (w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->Ycb en x bs tx msg fence first ->Yaw x ->YYJ bs tx msg fence first x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->Yx mid=Yx y ->memaddrs mid=memaddrs y ->be mid=be y -> (forall a,w2n rec<=w2n a ->memory y a=memory x a) /\ (forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\ Yaw y/\w2n(YD bs)+59<=w2n tx/\Yfm x y bs tx msg fence first/\ (forall p r,List.In(p,r)frames ->forall b len,YeO en p b len ->forall a,YC b len a ->memory y a=memory x a).
Lemma YiYW(en mid:T)child(rec parent prev:word 64)rest message bs pl rows n bo arr tx log builder msg fence first:w2n rec<=w2n child ->Yam en bs pl rows n bo arr tx log builder msg fence first ->scratchStart<=w2n rec ->mapped en ->YF en child ->YH child ->Ycx en bs tx msg fence first((parent,prev)::rest) ->Yaw en ->returned_deposit en en mid child message -> (exists target,Yl en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\YhQ en bs tx msg fence first target) ->YiYV en mid child rec message bs tx msg fence first((parent,prev)::rest) ->YiYE en mid child rec parent prev rest bs tx msg fence first/\ YiYH en mid bs tx msg child/\spendable mid child<=spendable en child.
Proof.
intros Ord Tables Low M A Fr(owns&R&Seg)Links Ret(target&Read&Above0&Held)Publish.
pose proof R as(hp&os&fs&ws&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Yh7U en en mid child message hp Fr M A H Cap Ret)as(c&x&y&rv&len&key&At&Debit&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZH en c x child _ _ Fr Fee Heap)as Step.
destruct(Ygpq en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia. }
destruct(Ygpp en x bs pl rows n bo arr tx log builder msg fence first _ _ Step Tables)as(Pass&_).
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32).
{ intro Above;unfold Yl;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yo child i)in Eq by lia;lia. }
assert(Tgt:YYJ bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.
destruct(Yi0W en bs tx msg fence first key Held)as(wide&T&Query).
exists key,wide;exact(conj Addr(conj(Pass wide T)Query)). }
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto)) (proj2 Safe(strlit "frame_mem_ptr")ltac:(cbn;tauto))ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity)Zero Code Len Addr Cell Msg Small Bound Pass(YuA en x bs tx msg fence first owns _ _ R Step Links)Tgt Body MG D B)as(Wy&Ky&Caller&Limit&Reg&Park).
pose proof(f_equal fst MG:memory mid=memory y)as Mem.
pose proof(f_equal snd MG:globals mid=globals y)as Glb.
split.
2:{ split.
- right;split.
+unfold Yl;rewrite Mem,Wy;[exact Zero|].
destruct Fr as(_&Roof&_);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia.
+exact(conj(YIp y mid MG D B Caller)Limit).
- refine(N.le_trans _ _ _ _ Debit).
assert(Keep:forall i,i<=192 ->Yl mid child i=Yl x child i).
{ intros i I;unfold Yl;rewrite Mem;apply Wy.
destruct Fr as(_&Roof&_);assert(U:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
unfold spendable,Ybn;rewrite !Keep by lia;reflexivity. }
split;[intros q Above Off;rewrite Mem,(Wy q Above);apply(proj1 Safe);[lia|exact Off]|].
split;[intros k I;rewrite Glb,(Ky k I);exact(proj2 Safe k I)|].
split.
- intros Q Tq;destruct(Reg Q(Pass Q Tq))as(Q1&R1&Sub).
exists Q1;split;[|exact Sub].
exact(Yje y mid bs tx msg fence first Q1 R1 D B ltac:(intros;now rewrite Glb)ltac:(intros;now rewrite Mem)).
- intros p r I b len0 Part q Cell0;rewrite Mem,(Park p r I b len0 Part q Cell0).
apply(table_older_words _ _ _ _ Step);destruct(Fit _ _(proj1(Seg p r I b len0 Part)))as(_&_&End).
destruct Cell0;lia.
Qed.
Lemma YiYX(start x en:T)bs pl rows n bo arr tx log buf msg fence first floor child rec parent prev message rest cut:mapped en ->YbZ start x ->YkQ x en ->YsA x en child rec parent prev(n2w 2)message rest ->Yaw en ->YbX bs tx log bo arr floor ->YiY8 bs pl rows n bo arr tx log buf msg fence first en ->YTd en[(parent,prev)]bs pl rows n bo arr tx log buf msg fence first ->Yi0d en bs tx msg fence first -> (forall sn mid,reached Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->cut<=clock mid ->returned_deposit en en mid child message ->YiYV en mid child rec message bs tx msg fence first[(parent,prev)]) ->YiYI en bs tx msg fence first child rec parent prev message cut.
Proof.
intros Me Bank High(Chain&_&_&Fc&Low&Gap&Ahead&Fr&Room&A&R&Link)Links Geo(Joint&ev&r&p&pr&k&m&Stack&Lk&Above&_&_&_&_&_&_&Reserve&_)Park Frames Create.
destruct(Yh6r start x en child rec _ Bank Chain Low High)as(Ce&Sep).
pose proof Stack as(Ev0&Cur0& (empty&Empty) &_);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Lk as(P0&P8&_).
pose proof Link as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
refine(YiYU en bs pl rows n bo arr tx log buf msg fence first floor child rec parent prev message _ empty cut Me Fc(proj1 Ce)Empty Links Geo Low Above Fr Reserve Park Ce Sep _).
intros sn mid Path Eq K Ch Msg Run Time Ret.
refine(YiYW en mid child rec parent prev[]message bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ltac:(lia) (proj1(proj1(proj1 Joint)))Low Me(proj1 Ce)Fc Reserve Links Ret _(Create sn mid Path Eq K Ch Msg Run Time Ret)).
pose proof(proj1 Ret)as Zero.
destruct Frames as(kid&slot&par&Active&Current&_&_&_&kind&pm&Tag&Msg0&Target).
unfold YF in Active;rewrite(proj1 Ce)in Active;injection Active as<-.
rewrite(proj1(proj2 Ce))in Current;injection Current as<-.
rewrite(proj1(proj2(proj2 Link)))in Tag;injection Tag as<-.
rewrite(proj2(proj2(proj2 Link)))in Msg0;injection Msg0 as<-.
exact(Target eq_refl Zero).
Qed.
End QcWn.
Module Q4i.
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
Import QaC QfJ Qb8p Qb2 Qas QZ QT QU Qdv QbU QaE Qit QQ Qac QbG QJ Qcy Qb8w QFe QyO QcB Qb4F Qkq QcGw Qkf Qb0R QaK Qat QaT Qae Qbs Qa0 Qco.
Open Scope N_scope.
Import alignment.
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem YiYY {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped s ->(forall b len,base b len ->owns b len) ->YbF s log ->YbX bs tx log bo arr floor ->w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->reg s ->evaluate(del,s)=(Some(panSem.Return rv),t) ->Yaw s ->reg t/\Yaw t/\forall b len a,owns b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg M Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Room Spec Mut Slot Tab Key R Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Ali&Max&BL&TL&MF&Ff&Fh&Gbs&Ts&_&_&_&_&_&Bounds).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len B;apply Base;now left).
assert(Tables:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(Yd3 s bs tx msg fence first owns _ Cover(proj1 R))).
destruct(Yeat del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia)J Cap Tab Key(reached_root _ _)Run)as[Early|(en&last&v&At&Del&Frame&_&Arg&_&Fields&_&hp&top&H&Next&Al&Span&Bs&Txs&Acc&Ix&Dom&Byte&Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(Yhr s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R(Base _ _(or_intror(conj eq_refl eq_refl)))Room Fr _ _);now rewrite Gl|split;[exact(YuA s t bs tx msg fence first owns h h(proj1 R)Fr Links)|intros;now rewrite Mem]].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
assert(Older:Yyo s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log YP)by(apply Cover;left;left;unfold YbC;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm[<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(YepU s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
assert(L:Yaw en).
{ refine(YON s en bs tx msg fence first h top owns log YP 0(proj1 R)H Next(proj1 Span)ltac:(right;split;lia) (or_introl Own)Bs Txs Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
intros a _ FitA Away;apply Older;lia. }
assert(Link:Yf1C en dst).
{ intros hp0 row Heap Eq Ready.
rewrite<-Bs in Gbs;rewrite<-Txs in Ts.
destruct(proj1(proj2(L bs tx Gbs Ts))spec Spec)as(h0&other&Heap0&Cell&Live).
unfold Yn in Heap,Heap0;rewrite Heap in Heap0;injection Heap0 as<-.
assert(E:row=other)by(apply(Ya9 en hp0 hp0 row other Ready(proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(YhoQ en last bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns spec dst v Cover(proj1 Ren)(proj2 Ren)Spec Mut Field(path_mapped _ _ _ _ M At)Arg Del)as(G&C&Words).
+intros _ h0 row H0((_&Sel) &_)Ready;exact(Link _ row H0 ltac:(congruence)Ready).
+split;[exact(Ygz last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
split.
{ apply(Ycc last t Frame).
exact(Yf1Y en last bs tx msg fence first owns spec dst v(proj1 Ren)ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)L Spec Field(path_mapped _ _ _ _ M At)Arg Del). }
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_&_&Hi);destruct Cell;lia|exact Away].
Qed.
End Q4i.
Module Q4m.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QhV Qcw Qas QT Qb0a QU QbU QcC QQ Qac QJ QbML Qb94 QcB QN Qat Qay QaT Qa0 Qco.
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
Theorem YiYZ {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let key:=YD bs in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->(forall b len,base b len ->owns b len) ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->Yaw s ->Yaw t.
Proof.
intros key base reg M Cover Name At Init Run Links.
assert(Own:owns key 64)by(apply Cover;left;left;apply QhV.active_key_region).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&Ts&_&_&_&_&_&Bounds).
destruct(Bounds key 64 Own)as(_&_&Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(Y3h en s tx(proj1 M)At Ts)as(dst&k&_&Cell&T&K&V).
pose proof(reached_mark_key en s key(proj1 M)Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
refine(Yf21 s t bs tx msg fence first owns false spec dst key(n2w 1)ret(proj1 Init)ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)Links ltac:(intro E;discriminate E)_ Cell(path_mapped _ _ _ _ M At)T Key V Fit _ Run).
- unfold tx_rows;cbn[List.In];tauto.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j&J& ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold YC;rewrite(YoB key 52 j Fit J).
pose proof(N.div_mod(w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
End Q4m.
Module QcWo.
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
Theorem history_clear_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in let key:=YD bs in mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbF en log ->YbX bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->forall watch,((exists region size,owns region size/\YC region size watch/\w2n arr+128<=w2n region) \/scratchStart<=w2n watch) ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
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
assert(Above:w2n arr+128<=w2n watch).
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
End QcWo.
Module Q2Z.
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
Import QaC QfJ Qb8p Qb2 Qas QZ QT QU Qdv QbU Qaa QaE QQ Qac Qd6 QJ Qab Qcy QyO Qb94 QcB Qb4F Qkq Qb8q QkY Qat QaT Qae Qa0 Qco.
Open Scope N_scope.
Import alignment.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem YiYa {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped s ->(forall b len,base b len ->owns b len) ->YbF s log ->YbX bs tx log bo arr floor ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst -> ~List.In(record_offset spec)[8;24;40;56] ->Yca(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->Yaw s ->reg t/\Yaw t/\forall b len a,owns b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Member Off Slot Mut Query Tab K0 Value R Run Links.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&_&_&_&_&Bounds).
destruct(Y0w jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YepU s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(After:w2n log+YP<=w2n tx)by lia.
assert(L:Yaw en).
{ refine(YON s en bs tx msg fence first h top owns log YP 0(proj1 R)Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Strong:Yf1C en dst).
{ intros hp row H Eq Ready.
rewrite<-(Nm _(or_introl eq_refl))in Bs;rewrite<-(Nm _(or_intror(or_introl eq_refl)))in Ts.
destruct(proj1(proj2(L bs tx Bs Ts))spec Member)as(h0&other&Heap&Cell&Live).
unfold Yn in H,Heap;rewrite H in Heap;injection Heap as<-.
assert(E:row=other)by(apply(Ya9 en hp hp row other Ready(proj1 Live));congruence).
subst row;exact(proj2 Live). }
destruct(Yf1F false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns Base(path_mapped _ _ _ _ Ms Visit)Ren Member Mut Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_&RF&Cells).
split;[exact(Ygz fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
split.
{ apply(Ycc fin t End).
exact(Yf21 en fin bs tx msg fence first owns false spec dst key val v(proj1 Ren)ltac:(apply Base;left;left;left;left;auto)ltac:(apply Base;left;left;right;auto)L ltac:(intro FalseEq;discriminate FalseEq)Member Field(path_mapped _ _ _ _ Ms Visit)T K V(proj1 Query)(proj2 Query)Exec). }
intros b len a O Cell Away;change(memory(Yj t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End Q2Z.
Module QcWp.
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
Theorem history_commit_word {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbF en log ->YbX bs tx log bo arr floor ->forall watch,((exists region size,owns region size/\YC region size watch/\w2n arr+128<=w2n region) \/scratchStart<=w2n watch) -> (forall u v value,reached commit en clear_storage u ->reg u ->Yaw u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v -> (reg v/\Yaw v) /\memory v watch=memory u watch) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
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
End QcWp.
Module QcWq.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qas QT QcQ QU QcH4 QcGr QcH6 QbU Qan Qao QcH5 Qah QQ Qac Qai Qd6 Qaf QJ Q7L QcB Qj5 QN QG Qd3.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import Parameters.
Import Qya QbgI QQM.
Theorem YiYb input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->YgO start getter en ->reached QG.entry_call start getter en -> (exists fp sp,FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Yca 20 owns key ->YbE en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ygiv en mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root(fp&sp&Fp&Sp&Le)Run Time Room Sub Addr Operand Init top Top.
rewrite Top in Sp;injection Sp as<-.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Ce.
assert(M:mapped en)by exact(path_mapped _ _ _ _(conj C(YQ guestAst _ s0 D))Root).
split.
- intros a High Above.
assert(Order:Yeq(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
exact(YiMF input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>Yhoi en x _ Ce Order At)High Run Time Room Sub Addr Operand Init).
- split.
+intros name I;destruct(decide(name=strlit "scratch_ptr"))as[->|Ne].
*rewrite Top;exact(YMB en mid top val M Top Run).
*apply(Yt1 en mid _ Ce Run);cbn in I;intuition congruence.
+split;[exact(proj1(evaluate_invariants _ _ _ _ Run))|].
intros low A;exact(YfYN en mid low val Ce A Run).
Qed.
End QcWq.
Module QcWr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas QqP QT Qa2 QU Qdv QbU Qan Qah QQ Qac Qai Qd6 QJ QcWo QcWp QcWq QYN QZI Qya QcB QY QN QG Qay Qd3 Qco.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi guestAst.
Definition YiYc {F}(x y:state 64 F):=forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Definition Y3G {F}(x:state 64 F)(watch:word 64):=exists fp sp,FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n fp<=w2n sp/\w2n sp<=w2n watch.
Lemma YiYd {F} b(x y:state 64 F)v:b=Yh guestFn_modify_state_commit \/b=Yh guestFn_jset ->code x=Yi ->evaluate(b,x)=(Some(panSem.Return v),y) ->YiYc x y.
Proof.
intros Kind C Run k I.
refine(YbN k _(YbK k 14)b _ x y _ C Run).
destruct Kind as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).
Definition YiYe:=forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->forall body x out v key,(body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->reached root entry body x ->Ya x(strlit "addr")key ->Yca 20 wide key ->Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->Y3G x watch ->Good wide out/\YiYc x out/\memory out watch=memory x watch.
End Updates.
Theorem YiYf input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b n,Yaj(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor ->YbF entry log ->YW9 root ->YgO start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->forall watch,scratchStart<=w2n watch ->YiYe root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room watch High.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time(fp&sp&Fp&Sp&Le&Top).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yaj(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(YmB root entry _ x log(proj1 M)Stable To J)as Names.
pose proof(YiYd _ x out v(or_introl eq_refl) (proj1(path_mapped _ _ _ _ M To))Run)as Keys.
refine((fun H:(_/\memory out watch=memory x watch)=>conj(proj1 H)(conj Keys(proj2 H)))_).
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch(or_intror High)_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo1 input ctxt s0 k out0 _ u D Out(reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(YmB root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch(or_intror High)Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:YgO start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiMK _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query)) (YiML _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- destruct(YiYb input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v key D U P Nib Sponge Bl Arr Floor O To(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Le))))Run Time Room Sub Name Query R sp Sp)as(Keep&Keys&_).
exact(conj Keys(Keep watch High Top)).
Qed.
End QcWr.
Module QcWs.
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
Import QbjA Qbj9 QbjB QbRC QZ QT QU Qaa Qao QaG QaU QQ QxP Qac QJ QaV QFe QcB QY Qae Qbs Qco Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QMD QbRD.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YiYg(watch:word 64)(root:prog 64):=forall x fin hp len v,reached root entry(Yh guestFn_set_code)x ->YYJ bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->reg x/\Yaw x ->memory fin watch=memory x watch.
Theorem YiYh(last:state 64 F)child r(watch:word 64):mapped entry ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->YF entry child ->YH child -> (forall v,r=Some(panSem.Return v) ->Yi0X entry bs tx msg fence first child) ->YiYg watch(Yh guestFn_create_finish) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->reg entry/\Yaw entry ->memory last watch=memory entry watch.
Proof.
intros M Owned Room Before Active ChildPlaced Targets Publish Run Flow Time Init.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as(pm&key&Ch&Ms&Cell&Above&Held).
destruct(Ygpr entry last child pm ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(proj1(proj1 Init))as(hp&os&fs&ws0&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(Ygpt c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YZH entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(Ygpq entry c x child _ Fee Gl High)as(_&Keep).
unfold Yl in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_&Roof&_);rewrite(Yo child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:YYJ bs tx msg fence first x).
{ destruct(Yi0W entry bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YGk entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:reg x).
{ refine(Yhr entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M(proj1 Init)Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia) (conj Rx(YuA entry x bs tx msg fence first owns _ _(proj1(proj1 Init))Step(proj2 Init))))as Py.
pose proof(f_equal fst Back:memory done_=memory last)as End.
rewrite<-End,(f_equal memory Close:memory done_=memory y),Py.
apply(table_older_words _ _ _ _ Step);pose proof(Fits packet bytes Owned);lia.
- destruct(Yg6t entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun a=>a=watch)last child(Some(Exception tag err))M Owned Room ltac:(intros a ->;exact Before)Active ChildPlaced ltac:(intros v H;discriminate H)Run Flow Time(proj1 Init))as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End Registration.
Import QcWd Qnt QcF SiteTracker Qcu.
Lemma YiYi {F}(en:state 64 F)lower(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop) (watch:word 64):mapped en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n packet ->YiYg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Qcu.finish_body ->YiY0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch.
Proof.
intros M Owned Room Before Publish site args x body ls rt r z At Here Enter call Body Flow Time Site R _.
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(B:body=Yh guestFn_create_finish)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
change(YbE call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw call ->exists child,YF call child/\YH child/\ (forall v,r=Some(panSem.Return v) ->Yi0X call bs tx msg fence first child))in Site.
destruct(Site R)as(child&Active&Placed&Targets).
refine(YiYh call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns z child r watch Mx Owned Room Before Active Placed Targets _ Body Flow Time R).
intros u v hp len rv Hit.
exact(Publish u v hp len rv(reached_trans _ _ _ _ _ _(YbD _ _ _ _ _ _ _ _ _ Path Here Enter)Hit)).
Qed.
End QcWs.
Module QcWt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qas QT Q8d QU QbU QlD Qan QQ Qac Q69 Qd6 QJ QaV Q3d QcWs QyO QcB QcGt QY QN QJi QG Qae Qco Qad Qat.
Open Scope N_scope.
Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition YiYj(watch:word 64):=forall call site fin hp ptr len value,reached root entry(Yh guestFn_set_code)call -> (exists key,Ya call(strlit "addr")key/\Yca 20 owns key) ->reached(Yh guestFn_set_code)call Yjj site ->Yn call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yab hp(n2w 32)in w2n hp+32<=w2n top ->Yn site top ->evaluate(Yjj,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yaj owns hp top) ->Yaw site ->memory fin watch=memory site watch.
Theorem YiYk start(watch:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->w2n YG<=w2n watch ->(exists b n,owns b n/\YC b n watch) ->YiYj watch ->forall call fin ptr len value,reached root entry(Yh guestFn_set_code)call -> (exists key,Ya call(strlit "addr")key/\Yca 20 owns key) ->Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,call)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg call owns/\Yaw call ->memory fin watch=memory call watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Low Before Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init&Links).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&Fm&Mf&TopFit&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(YfrB call fin hp len _ _ _ value Mc Ptr Max Len(YfrE start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yab hp(n2w 32))in*.
assert(Group:reg site(Yaj owns hp top)).
{ refine(YhoM call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(Ymf _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yaw site).
{ refine(YON call site bs tx msg fence first hp top owns hp 0(w2n YG) (proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a LBound High _;exact(Mem a LBound High). }
pose proof(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group L)as Keep.
rewrite(f_equal memory Last:memory fin=memory last),Keep.
destruct Before as(b&n&O& (Lo&Hi));pose proof(Fits b n O).
apply Mem;[exact Low|lia].
Qed.
End Hash.
Local Opaque evaluate Yi guestAst.
Theorem history_set_code_word {F}(start en:state 64 F)lower root(bs pl rows n bo arr tx log buf ws dir:word 64)floor(msg fence first packet stop:word 64) (protected:word 64->N->Prop) (watch:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root en ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->w2n arr+128<=w2n watch ->(exists b n,protected b n/\YC b n watch) ->let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b size,base b size ->protected b size) -> (forall wide:word 64->N->Prop,(forall b l,protected b l ->wide b l) ->YiYj root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide watch) ->YiYg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected watch root.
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
End QcWt.
Module QcWu.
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
Local Opaque evaluate Yi guestAst.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).
Definition YZR:=forall wide:word 64->N->Prop,(forall b l,owns b l ->wide b l) ->forall body x out v key,(body=Yh guestFn_get_account \/body=Yh guestFn_modify_state_commit) ->reached root entry body x ->Ya x(strlit "addr")key ->Yca 20 wide key ->Good wide x ->evaluate(body,x)=(Some(panSem.Return v),out) ->lower<=clock out ->Good wide out/\memory out watch=memory x watch.
Lemma history_code_updates:mapped entry -> (forall b n,Yaj(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbX bs tx log bo arr floor ->YbF entry log ->YW9 root ->w2n msg+176<=w2n packet ->forall b l,owns b l ->w2n arr+128<=w2n b ->YC b l watch ->YZR ->YiYj root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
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
End QcWu.
Module Q7m.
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
Import QaC QfJ Qui QXd Qas QU Qdv Qcu FrameIterationWork Qa4 QaR QQ QaH Qac Qb5 QJ Qab QcSO QcWd QcWl Qlr Qnt QhP Qha QfY Qf1 QcB QY QN Qat Qco.
Import QcWs QcWt QG Qan QcWu Q63 Qao QMD QaV Qb3 QaQ Qad Qbs QT QcWr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition Ykw(en:state 64 HostMemory.HostMemory)lower(GoalAt:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->Prop):=forall u v hp len rv,reached Qcu.finish_body en(Yh guestFn_set_code)u ->YYJ bs tx msg fence first u ->Ya u(strlit "code")hp ->Ya u(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->G u ->GoalAt u v.
Definition history_setter_heap(u v:state 64 HostMemory.HostMemory):=Ycb u v bs tx msg fence first/\ forall more,Y7 u bs tx msg fence first more ->forall b l watch,more b l ->w2n arr+128<=w2n b ->YC b l watch ->memory v watch=memory u watch.
Definition YrE(u v:state 64 HostMemory.HostMemory):=forall w,scratchStart<=w2n w ->Y3G u w ->YiYc u v/\memory v w=memory u w.
Lemma history_finish_from_creation start s lower sel:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start driver s ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YbX bs tx log bo arr floor -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) -> (forall x,live_history L s x ->Yan Yar x=true ->lower+1<=clock x ->YhT start s bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L s x ->Yan Yar x=true ->lower+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) -> (forall b len,sel b len ->owns b len) -> (forall a,YdU L s a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall en,reached driver s Qcu.finish_body en ->YbF en log ->forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->YC base len p ->YZR Qcu.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) -> (forall en,reached driver s Qcu.finish_body en ->YbF en log ->Ykw en lower history_setter_heap) -> (forall en,reached driver s Qcu.finish_body en ->YbF en log ->Ykw en lower YrE) ->finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel.
Proof.
intros M0 Addr Root Sponge Floor Arr M Owned Room Geo Cover Heads Storage Incl Stored Words Heap Cells a b At Done E Cut Origin Ga ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow Time Gn Frames.
split.
2:{ intros base len p Sel Low Top Cell.
refine(YiYi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _ Path Here))Owned Room _ _).
2:{ refine(history_set_code_word start en lower Qcu.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p M0 Addr(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Here)))Sponge Floor Arr _ _ _ _).
- destruct Cell;lia.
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
destruct Geo as(_&_&_&Tx&_).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.
End Driver.
End Q7m.
Module QcWv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork Qa4 Qbq QaR Qb6 Qha QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
  Section Forward.
Context {F:Type}(Live:state 64 F->Prop).
Inductive live_path:state 64 F->state 64 F->Prop:= |done_path a:live_path a a|more_path a b c:evaluate(YR,dec_clock a)=(None,b) ->Live a ->(Yan Yar b=true ->Live b) ->live_path b c ->live_path a c.
Lemma YiYl head y:live_history Live head y ->live_path(Yc9 head)y.
Proof.
intros H;induction H as[|a b H P _ _ Step A B];[constructor|].
clear H;induction P as[|x m n St Lx Lm Path IH].
- exact(more_path _ _ _ Step A B(done_path _)).
- exact(more_path _ _ _ St Lx Lm(IH Step A)).
Qed.
Lemma YiYm head x:Qbq.driver_prefix head x ->forall y,live_history Live head y ->clock y<clock x ->live_path x y.
Proof.
intros Past;induction Past as[|a b P IH On Step];intros y H Lt.
- exact(YiYl head y H).
- destruct(Qb6.Yfe a On)as(w&_&_&Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(IH y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as<-;exact Tail.
Qed.
Lemma YiYn head x y:Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->live_history Live head y ->Live x/\Live y.
Proof.
intros P On Step Again H.
destruct(Qb6.Yfe x On)as(w&_&_&Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock y<=clock x-1)in Less.
pose proof(YiYm head x P y H ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as<-;exact(conj A(B Again)).
Qed.
End Forward.
End QcWv.
Module QcWw.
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
Import extra.
Import HostMemory.
Import QcD Qbmp QbmM FrameIterationWork Qa4 Qbq QaR QpH QN Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiYo(head:S)lower(packet:word 64):Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->forall hp ws item next,Yn x hp ->Yaz x ws item ->Yaz y ws next ->Y9T x y ws(Yq item) ->w2n packet+96<=w2n hp/\Yo5 hp item next.
End QcWw.
Module QoM.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcD QbmM Qpa Qav FrameIterationWork Qa4 Qch QbI Qc7 Qcm Qbq QaR QaH Qfe Qfj Qaq QJ QcWw QpH QaS Qfv QY QN Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YiYp(p:prog 64):bool:=match p with|While(Cmp NotEqual(Var Local k) (Const _))_=>bool_decide(k=strlit "go") |_=>false end.
Local Example history_loop_checks:forallb(YaF YiYp writer_family)(functions guestAst)=true/\ check_marks[]YaA=true/\Yg5 YaA=true/\ excludes_site YmH YmR YaA=true/\YiYp Yb8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YiYq {F}(s head x:state 64 F)low:code s=Yi ->YaK low(globals s) ->reached YaA s driver head ->Qbq.driver_prefix head x ->YaK low(globals x).
Proof.
intros Code Init At Pr.
destruct history_loop_checks as(Table&Marks&Pure&NoInit&Mark).
assert(NoReset:forall p z a,reached YaA s p z ->YN p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
exact(YnQ YaA s low Code NoReset YiYp Table Marks Pure Init Yb8 x(reached_trans _ _ _ _ _ _ At(Ycl head x Pr))Mark).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y7Z(head:S)lower:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->forall hp ws item next,Yn x hp ->Yaz x ws item ->Yaz y ws next ->Y9T x y ws(Yq item) ->Yo5 hp item next.
Lemma YiYr(s head:S)lower(packet:word 64):code s=Yi ->YaK(w2n packet+96)(globals s) ->reached YaA s driver head ->Y7Z head lower ->YiYo head lower packet.
Proof.
intros Code Init At Carry x y Pr On Step Again Lt hp ws item next H Old New Change.
split;[|exact(Carry x y Pr On Step Again Lt hp ws item next H Old New Change)].
destruct(YiYq s head x _ Code Init At Pr)as(h&Ptr&Bound&_).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-;exact Bound.
Qed.
End QoM.
Module QcWx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QkL QcD QbmM QZ Qe0 QbW QaF Qaa Qcp FrameIterationWork Qa4 QbT Qam Qcm Qbq QaR QQ QaH Qbz Qb6 Qac Qaz Qb5 QlQ QJ Qab QoM QpH QY QN Qau QG Qap Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYs(x y:S)hp ws item base:Yn x hp ->Yaz x ws item ->base<=w2n ws -> (forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) -> ~Y9T x y ws(Yq item).
Proof.
intros Hp(h&Ptr&_&_&Low&Ready)Start Keep.
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
pose proof Ready as(_&_&_&Room&_).
pose proof(YlI x hp ws item Low Ready(Yq item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_&_&Bound).
pose proof(w2n_lt hp).
intros[Diff|(i&J&Diff)];apply Diff;unfold Yl;apply Keep.
- rewrite Yo by lia;lia.
- rewrite Yo by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite Yo by lia;lia.
- assert(i<=80)by(cbn in J;intuition lia).
rewrite Yo by lia;lia.
Qed.
Definition YiYt(start head:S)lower:Prop:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->source_work YE YR(dec_clock x)=Some j ->YU9 start x ->forall hp ws item next,Yn x hp ->Yaz x ws item ->Yaz y ws next ->Y9T x y ws(Yq item) ->let Goal:=Yo5 hp item next in(YbH(dec_clock x)y j ->Goal) /\ (forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u -> ~Yfd a op ->Goal).
Theorem YiYu(start head:S)lower:mapped start ->reached QG.entry_call start driver head -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->YU9 start x) ->YiYt start head lower ->Y7Z head lower.
Proof.
intros M At Heads Cases x y Past Enabled Run On Time hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past Enabled ltac:(lia))as Head.
destruct(Qb6.Yfe x Enabled)as(w&Guard&NZ&Cl).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaC YE YR(dec_clock x))as(j&W).
destruct(Cases x y j Past Enabled Run On Time W Head hp ws item next Hp Old New Change)as(Clean&Other).
destruct(classic(YbH(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(YlZ _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(Ykm _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybj(YaX(dec_clock x))pc)in*.
apply(Other pc u op NC Pc Site Fetch Call End).
intros Price.
destruct Head as(ev&rec&tail&root&stack&Exec&Nest&_).
destruct(YaL _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(YeA x a ev rec eq_refl Exec)as Ea.
pose proof Old as(h&Ptr&_&Hi&_).
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YGU a u ev rec hp op Price Fetch(path_mapped _ _ _ _ M Site)Fe(YcS a ev rec Ea)Gap(proj1 Ea)Hp Hi Call)as(_&_&Keep).
refine(YiYs x y hp ws item 0 Hp Old(N.le_0_l _)_ Change).
intros addr _ Fit;rewrite(f_equal(@memory 64 HostMemory.HostMemory)End:memory y=memory u).
exact(Keep addr Fit).
Qed.
End QcWx.
Module QcWy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QcD Qfg QbmM Qaw Qan QaF Qcp FrameIterationWork Qa4 QbT Qam Qah Qcm QaE Qbq QaR QQ QaH Qai Qci Qaz Qb5 QJ Qab QoM QcWx QfY QpH QcTn QY QN Qau QG Qap Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiYv(start head:S)lower bs pl rows n bo arr tx log buf msg fence first:Prop:=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->source_work YE YR(dec_clock x)=Some j ->Yr4 start bs pl rows n bo arr tx log buf msg fence first x ->forall hp ws item next,Yn x hp ->Yaz x ws item ->Yaz y ws next ->Y9T x y ws(Yq item) ->let Goal:=Yo5 hp item next in(YbH(dec_clock x)y j ->Goal) /\ (forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u -> ~Yfd a op ->~YiSF a op ->Goal).
Theorem YiYw input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->Yr4 start bs pl rows n bo arr tx log buf msg fence first x) ->YiYv start head lower bs pl rows n bo arr tx log buf msg fence first ->Y7Z head lower.
Proof.
intros D start At U P Front Before After Heads Cases.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
apply(YiYu start head lower M At).
- intros x Past On Lt;exact(proj1(proj1(Heads x Past On Lt))).
- intros x y j Past On Run Next Low W _ hp ws item next Hp Old New Change.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Past On ltac:(lia))as Inv.
destruct(Cases x y j Past On Run Next Low W Inv hp ws item next Hp Old New Change)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(YiSF a op))as[Placed|R];[|exact(Other pc u op NC Pc Site Fetch Call End No R)].
destruct(YiSG a op Placed)as(Kind&Buffer).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(Ymi start x Yb8 lower M(Yac _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj1(YiSD input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia)Kind Front Arena Buffer Fetch Call Before After Inv))as(w&q&A&B).
destruct(live_cache_unique x ws item w q Old A)as(E&F);subst w q.
destruct(live_cache_unique y ws item ws next B New)as(_&Eq);subst next.
intros b len _ _ _ Gap;exact Gap.
Qed.
End QcWy.
Module QcWz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QcD QeO QbmM QZ QaF Qcp FrameIterationWork Qa4 QbT Qam Qcm Qbq QaR QQ QaH Qb6 Qac Qaz Qb5 QlQ QJ Qab QcWv QcWy QmB Qha Q6J QfY QpH QcTn Qp1 QN Qau QG Qap Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Joint.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=Yr4 start bs pl rows n bo arr tx log buf msg fence first.
Definition YiYx(x y:S):=Yiu bs pl rows n bo arr tx log buf msg fence first y/\ (lower<clock y ->forall hp ws item next,Yn x hp ->Yaz x ws item ->Yaz y ws next ->Y9T x y ws(Yq item) ->Yo5 hp item next).
Definition YiYy(Live:S->Prop):=forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->source_work YE YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yj y<>Yj x -> (YbH(dec_clock x)y j ->YiYx x y) /\ (forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u -> ~Yfd a op ->reached driver head Yz a ->List.In(w2n op)YfS ->YiYx x y).
Lemma YiYz(Live:S->Prop):mapped start ->YkO head lower Live ->YiSK head(lower+1)Live ->YiYy Live ->YiSH start head lower bs pl rows n bo arr tx log buf msg fence first Live/\ ( (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->live_history Live head x) ->YiYv start head lower bs pl rows n bo arr tx log buf msg fence first).
Proof.
intros M Fuel Buff Writers.
assert(H:forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<=clock y ->source_work YE YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yj y<>Yj x -> (YbH(dec_clock x)y j ->YiYx x y) /\ (forall pc u(op:word 8),let a:=Ybj(YaX(dec_clock x))pc in ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u -> ~Yfd a op ->~YiSF a op ->YiYx x y)).
{ intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
destruct(Qb6.Yfe x On)as(_&_&_&Pos).
assert(Time:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Ycl head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head Yz a)by exact(Ykm _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(Yi3M a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold YiSF.
+now left.
+right;now left.
+right;right;now left.
+right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia)Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(YHu start a x(proj1 M)Site eq_refl(Fuel x Past On Time History a op eq_refl LocalSite Fetch(or_introl Range))).
}
split.
- intros x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(H x y j Past On Run Next Low W Lx History Ly Old Diff)as(End&Call).
split;[intro C;exact(proj1(End C))|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj1(Call pc u op NC Pc Site Fetch Exec Back No Rest)).
- intros Ready x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y(prefix_next _ _ _ Past On Run)Next Low)as Hy.
destruct(YiYn Live head x y Past On Run Next Hy)as(Lx&Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:Yj y<>Yj x).
{ intro E;revert Change;unfold Y9T,Yl.
rewrite(f_equal(@memory 64 HostMemory.HostMemory)E:memory y=memory x).
intros[N|(? &_&N)];exact(N eq_refl). }
destruct(H x y j Past On Run Next ltac:(lia)W Lx(Ready x Past On ltac:(lia))Ly Old Diff)as(End&Call).
split;[intro C;exact(proj2(End C)Low hp ws item next Hp X Y Change)|].
intros pc u op a NC Pc Site Fetch Exec Back No Rest.
exact(proj2(Call pc u op NC Pc Site Fetch Exec Back No Rest)Low hp ws item next Hp X Y Change).
Qed.
End Joint.
End QcWz.
Module Qq3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qan Qa4 QaE Qbq QaR QQ QaH Qb6 Qai QJ QcWv QoM QcWy QcWz QmB Qha QfY Qp1 QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiZ0(Live:S->Prop)head last:live_history Live head last ->forall x,Qbq.driver_prefix head x ->clock last<=clock x ->live_history Live head x.
Proof.
intros Past x Prefix;induction Prefix as[|a b P IH On Step];intro Time;[constructor|].
destruct(Qb6.Yfe a On)as(w&_&_&Pos).
pose proof(evaluate_clock _ _ _ _ Step)as Less;change(clock b<=clock a-1)in Less.
pose proof(YiYm Live head a P last Past ltac:(lia))as Path.
inversion Path as[|u v z Run A B Tail];subst;[lia|].
rewrite Step in Run;injection Run as<-.
exact(history_next Live head a b(IH ltac:(lia))P On Step A B).
Qed.
Theorem YiZ1 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YkO head lower Live ->YiSK head(lower+1)Live ->YiYy start head lower bs pl rows n bo arr tx log buf msg fence first Live -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->live_history Live head x ->Yr4 start bs pl rows n bo arr tx log buf msg fence first x) ->forall last,live_history Live head last ->lower<clock last ->Y7Z head(clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->live_history Live head x).
{ intros x Pr _ C;exact(YiZ0 Live head last Past x Pr ltac:(unfold cut in*;lia)). }
refine(YiYw input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D Site _ _ Front Before After _ _).
- intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia)).
- intros tag s scratch frame A T;exact(P tag s scratch frame A ltac:(lia)).
- intros x Pr On T;exact(Heads x Pr On ltac:(lia) (Ready x Pr On T)).
- refine(proj2(YiYz start head cut bs pl rows n bo arr tx log buf msg fence first Live M _ _ _)Ready).
+intros x Pr On T;exact(Fuel x Pr On ltac:(lia)).
+intros x Pr On T;exact(Buff x Pr On ltac:(lia)).
+intros x y j Pr On Run Next Low W Lx H Ly Old Diff.
destruct(Writers x y j Pr On Run Next ltac:(lia)W Lx H Ly Old Diff)as(End&Call).
assert(Lift:YiYx lower bs pl rows n bo arr tx log buf msg fence first x y ->YiYx cut bs pl rows n bo arr tx log buf msg fence first x y).
{ intros(C&Rel);split;[exact C|intro T;apply Rel;lia]. }
split;[intro Cleanup;exact(Lift(End Cleanup))|].
intros pc u op a NC Pc Visit Fetch Eval Eq No Here Byte.
exact(Lift(Call pc u op NC Pc Visit Fetch Eval Eq No Here Byte)).
Qed.
End Qq3.
Module Qsd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QbmM QZ QaF FrameIterationWork Qcm Qac QlQ Qab Q6J QcTn Qau.
Import Qan Qa4 QaE Qbq QaR QQ QaH Qb6 Qai QJ QcWv QoM QcWy QcWz QmB Qha QfY Qp1 QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qqn Qq3.
  Theorem YiZ2 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YkO head lower Live ->YiSK head(lower+1+1)Live ->YiWL start head(lower+1)bs pl rows n bo arr tx log buf msg fence first Live -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->live_history Live head x ->Yr4 start bs pl rows n bo arr tx log buf msg fence first x) ->forall last,live_history Live head last ->lower<clock last ->Y7Z head(clock last-1).
Proof.
intros D start M Site U P Front Before After Fuel Buff Writers Heads last Past Time.
set(cut:=clock last-1).
assert(Bound:lower<=cut)by(unfold cut;lia).
assert(Ready:forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->live_history Live head x).
{ intros x Pr _ C;exact(YiZ0 Live head last Past x Pr ltac:(unfold cut in*;lia)). }
refine(YiYw input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D Site _ _ Front Before After _ _).
- intros p s f args body ls sh A B C E T;exact(U p s f args body ls sh A B C E ltac:(lia)).
- intros tag s scratch frame A T;exact(P tag s scratch frame A ltac:(lia)).
- intros x Pr On T;exact(Heads x Pr On ltac:(lia) (Ready x Pr On T)).
- clear Past;intros x y j Past On Run Next Low W Old hp ws item next Hp X Y Change.
pose proof(Ready y(prefix_next _ _ _ Past On Run)Next Low)as Hy.
destruct(YiYn Live head x y Past On Run Next Hy)as(Lx&Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Diff:Yj y<>Yj x).
{ intro E;revert Change;unfold Y9T,Yl.
rewrite(f_equal(@memory 64 HostMemory.HostMemory)E:memory y=memory x).
intros[N|(? &_&N)];exact(N eq_refl). }
pose proof(Ready x Past On ltac:(lia))as Hist.
destruct(Writers x y j Past On Run Next ltac:(lia)W Lx Hist Ly Old Diff)as(End&Call).
split;[intro C;exact(proj2(End C)hp ws item next Hp X Y)|].
intros pc u op a NC Pc Visit Fetch Exec Back No Rest.
assert(TimeX:lower+1<=clock x)by lia.
destruct(Qb6.Yfe x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Ycl head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Visit))as Code.
assert(LocalSite:reached driver head Yz a)by exact(Ykm _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
refine(proj2(Call pc u op NC Pc Visit Fetch Exec Back No LocalSite _)hp ws item next Hp X Y).
apply(Yi3M a op);[|exact No|].
+intros[[[Ar|B]|T]|Mem];apply Rest;unfold YiSF.
*now left.
*right;now left.
*right;right;now left.
*right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(lia)Lx Hist a op eq_refl LocalSite Fetch No Mem)].
+intros Range;exact(YHu start a x(proj1 M)Visit eq_refl(Fuel x Past On TimeX Hist a op eq_refl LocalSite Fetch(or_introl Range))).
Qed.
End Qsd.
Module QlH.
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
Import extra.
Import HostMemory.
Import QhU QcD Qbmp QbmM Qag FrameIterationWork Qa4 Qcm Qbq QaR QQ Qac QN Qat Qau Qae.
Import Qq3 QoM Qlr Qha Qf1 Qab Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yf5(sel:word 64->N->Prop) (s:S):=forall ws item,Yaz s ws item ->forall p len,sel p len ->forall c k,YV item c k ->YU p len c k.
Lemma YiZ3 sel(x y:S):Yj y=Yj x ->Yf5 sel x ->Yf5 sel y.
Proof.
intros E H ws item L;apply(H ws item).
change(Yaz(Yj x)ws item);rewrite<-E;exact L.
Qed.
Theorem YiZ4 head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop)sel:mapped head -> (forall a,YdU Live head a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall last,live_history Live head last ->lower<clock last ->Y7Z head(clock last-1)) ->Yf5 sel head -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,YdU Live head a lower ->Yf5 sel a.
Proof.
intros M Stored Move Seed Bounds a(x&Prefix&On&Time&Eq&Hist).
apply(YiZ3 sel x a Eq).
clear a Eq.
induction Hist as[|a b P IH Past Enabled Step La Lb].
- exact(YiZ3 sel head(Yc9 head)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock b<=clock a-1)in Le.
specialize(IH Past Enabled ltac:(lia)).
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Past Enabled Step La Lb).
assert(Origin:YdU Live head a lower).
{ exists a;split;[exact Past|split;[exact Enabled|split;[lia|exact(conj eq_refl P)]]]. }
destruct(Stored a Origin)as(frames& (ws&item&_&_&Cache&Tables) &_).
intros w next New p len Sel c k Seg.
pose proof Cache as(hp&Ptr&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(path_mapped _ _ _ _ M(Ycl head a Past))as Ma.
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YR,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct(classic(Y9T a b ws(Yq item)))as[Change|Same].
+pose proof(Move b Hb ltac:(lia)a b Past Enabled Step On ltac:(lia)hp ws item next Ptr Cache New Change)as Carry.
destruct Tables as(h&_&_&_&H&_&_&_&TF&FM&MF&FH&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Bounds p len Sel)as(Lo&Size&End).
exact(Carry p len Lo ltac:(lia)ltac:(lia)(IH ws item Cache p len Sel)c k Seg).
+pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache p len Sel c k Seg).
Qed.
End QlH.
Module Qu4.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qpa Qav FrameIterationWork Qa4 Qch QbI Qc7 Qcm Qbq QaR QaH Qfe Qfj Qaq QJ QaS Qfv QN.
Import Qac QeD Qag Qb2 Qb6 Qfh Qha Qel Qae Qat QQ Qab Qad QoM QlT Qo0 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example YiZ5:forallb(YaF YiYp writer_family)(functions guestAst)=true/\ check_marks[]Yb8=true/\Yg5 Yb8=true/\ excludes_site YmH YmR Yb8=true/\YiYp Yb8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example directory_checks:forallb(entry_ok(strlit "bal_accounts")YhP)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")YhP YR=true/\ forallb(entry_ok(Yag false)YhP)(functions guestAst)=true/\ keeps_key(Yag false)YhP YR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiZ6 {F}(s t:state 64 F)hp:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YaK(w2n hp)(globals t).
Proof.
intros Code H Cap On Run.
destruct YiZ5 as(Table&Marks&Pure&NoInit&Mark).
assert(NoReset:forall p z a,reached Yb8 s p z ->YN p(strlit "mem_init")a ->False).
{ intros p z a Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Yfe s On)as(w&Guard&NZ&Cl).
refine(YnQ Yb8 s(w2n hp)Code NoReset YiYp Table Marks Pure _ Yb8 t _ Mark).
- exists hp;exact(conj H(conj(N.le_refl _)Cap)).
- eapply reached_child;[apply reached_root|exact(while_next_run _ _ _ w None t Guard NZ Cl Run(or_introl eq_refl))].
Qed.
Lemma YwU {F}(s t:state 64 F)dir ceiling:Yj t=Yj s ->YzR s dir ceiling ->YzR t dir ceiling.
Proof.
intros E(hp&parts&records&zones&Dir&Reads).
exists hp,parts,records,zones;split.
- exact(YuU s t hp dir parts records zones E Dir).
- change(Y7p(Yj t)hp dir parts records zones ceiling);now rewrite E.
Qed.
Import QkO.
Section Prefix.
Context {F:Type}(Live:state 64 F->Prop)(s:state 64 F)(dir:word 64)(ceiling lower lo:N)(owns:word 64->N->Prop).
  Definition YiZ7:Prop:=forall x y,Qbq.driver_prefix s x ->live_history Live s x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->Live x ->Live y ->Yfw dir lo ceiling owns x ->exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ YrD x dir ceiling parts records zones index/\ (forall b len,YeK x hp dir parts records zones b len \/YV index b len ->forall a,YC b len a ->memory y a=memory x a).
Theorem YCt:mapped s ->Yfw dir lo ceiling owns s ->YiZ7 ->forall x,live_history Live s x ->Yan Yar x=true ->lower<clock x ->Yfw dir lo ceiling owns x.
Proof.
intros M Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(YoC dir lo ceiling owns s(Yc9 s)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
specialize(IH On ltac:(lia)).
destruct(Writes a b Prefix P On Run Again Time La(Lb Again)IH)as(hp&parts&records&zones&index&H&Cap&Frozen&Keep).
pose proof(path_mapped _ _ _ _ M(Ycl s a Prefix))as Ma.
destruct(YiZ6 a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct directory_checks as(C&K&I&J).
exact(covered_step dir lo ceiling owns a b hp top parts records zones index IH Frozen Ma H Pt Grow D B(Yap _ _ C(YR,dec_clock a)(proj1 Ma)K _ _ Run) (Yap _ _ I(YR,dec_clock a)(proj1 Ma)J _ _ Run)Keep).
Qed.
End Prefix.
End Qu4.
Module QcX0.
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
Import QdB QcD Qel Qln Qab QN Qat Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnq QsH QkK QQ Qfg.
Import QJE QpH QBR.
  Definition YiZ8(zs:YzV):YzV:=fun ad j b n=>zs ad j b n/\16<=n.
Lemma YiZ9(s:S)hp dir ps rs zs:YcW s hp dir ps rs zs ->YcW s hp dir ps rs(YiZ8 zs).
Proof.
intros(H&Name&Low&Bounds&Index& [At Rc Cov Sep Pair Fit]).
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span& (p&m&Hd&L&U) & (q&r&Buf&B&E)).
exists l,data,n,cap;do 8(split;[assumption|]);split.
+exists p,m;split;[split;[exact Hd|lia]|lia].
+assert(Min:16<=Yuu k)by(destruct k;cbn;lia).
exists q,r;split;[split;[exact Buf|nia]|lia].
- exact Rc.
- intros ad j b n A[Z _];exact(Cov ad j b n A Z).
- intros ad peer j b n A B[Z _];exact(Sep ad peer j b n A B Z).
- intros ad peer i j A B Diff b n p k[Z _] [W _];exact(Pair ad peer i j A B Diff b n p k Z W).
- intros ad j b n A[Z _];exact(Fit ad j b n A Z).
Qed.
Lemma YiZA(s t:S)dir hp top parts records zones ws item next:Yhb6 s dir ->Yaz s ws item ->Yaz t ws next ->Yo5 hp item next ->YcW s hp dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b n,YeK s hp dir parts records zones b n ->forall a,YC b n a ->memory t a=memory s a) ->Yhb6 t dir.
Proof.
intros(h&ps&rs&zs&D&Gap)Before After Step Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yn in P,Q;rewrite Q in P;injection P as<-.
exists top,ps,(Yt6 s hp dir),(YiZ8 zs);split.
- apply YiZ9.
refine(Yp7 s t hp top dir ps ps _ zs(YML s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YH0 s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A(Z&Size).
destruct(live_cache_unique t ws next w q After Live)as(-> & ->).
pose proof(A _ _ _ D)as RecordAt.
destruct D as(_&_&_&Bounds&_& [_ _ Cov _ _ Fit]).
destruct(Cov ad j b n RecordAt Z)as(x&m&R&L&U).
destruct(Bounds x m R)as(Low&_).
refine(Step b n ltac:(lia)Size(Fit ad j b n RecordAt Z)_ c k Seg).
intros u l I;exact(Gap ws item Before u l I ad j b n RecordAt Z).
Qed.
End QcX0.
Module QoJ.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcD QbmM FrameIterationWork Qa4 Qc7 Qcm Qbq QaR QaH QJ QcWw Qfv QN.
Import Qac QeD Qag Qb6 Qha Qae QQ Qab QoM Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qu4 QkO QcX0 QJE QhU Qbmp.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YVy(Live:S->Prop) (s x:S):live_history Live s x ->Qbq.driver_prefix s x.
Proof. intros H;destruct H;[constructor|econstructor 2;eassumption]. Qed.
  Theorem YiZB(Live:S->Prop)head dir ceiling high lo owns:mapped head ->Yfw dir lo ceiling owns head ->Yhb6 head dir ->YiZ7 Live head dir ceiling high lo owns -> (forall x,live_history Live head x ->Yan Yar x=true ->high+1<clock x ->exists w item,Yaz x w item) -> (forall last,live_history Live head last ->high+1<clock last ->Y7Z head(clock last-1)) ->forall x,live_history Live head x ->Yan Yar x=true ->high+1<clock x ->Yhb6 x dir.
Proof.
intros M Cover Seed Writes LiveAt Moves x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(Yhb9 head(Yc9 head)dir eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Hb:live_history Live head b)by exact(history_next Live head a b P Prefix On Run La Lb).
destruct(LiveAt a P On ltac:(lia))as(ws&item&Cache).
destruct(LiveAt b Hb Again Time)as(w&next&New).
pose proof(YCt Live head dir ceiling high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia)La(Lb Again)Reads)as(hp&parts&records&zones&index&H&Cap& (h&Dir&_) &Keep).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M(Ycl head a Prefix))as Ma.
destruct(YiZ6 a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof Cache as(_&_&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YR,dec_clock a) (proj1 Ma)eq_refl _ _ Run)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
refine(YiZA a b dir hp top parts records zones ws item next(IH On ltac:(lia))Cache New _ Dir Ma D B Pt Grow _(fun p len J=>Keep p len(or_introl J))).
+destruct(classic(Y9T a b ws(Yq item)))as[Change|Same].
*exact(Moves b Hb Time a b Prefix On Run Again ltac:(lia)hp ws item next H Cache New Change).
*pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
intros p len _ _ _ Gap;exact Gap.
+refine(Yap(strlit "bal_accounts")YhP _(YR,dec_clock a)(proj1 Ma)_ _ _ Run);vm_compute;reflexivity.
Qed.
End QoJ.
Module QcX1.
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
Import QfJ Qas QdE Qdv QU0 QzJ QQ Qab QcSS Qb98 Qf1 QN Qat Qae Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YiZC {F}(a ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped a ->Yaw a ->YbX bs tx log bo arr floor ->YfZ bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(QdE.epilogue_call,a)=(None,ep) ->forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->forall p,YC b len p ->memory ep p=memory a p.
Proof.
intros M Links Bounds(_&_&_&addr&lo&prior&Low&State&Floor&_)Epi b len L Size End p Cell.
destruct(YeYE a ep(proj1 M)Epi)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
- exact(f_equal(fun x=>memory x p)Eq).
- assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
pose proof(Ycc a e Fe Links)as Le.
pose proof(YKk a e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Fe State)as Live.
destruct(YMS e last bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds(YV7 e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_&_&_&Pass).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_) &_).
assert(Below:forall q,Yn e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len Live(fun t I=>N.le_trans _ _ _ Low(Floor t I))Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl) (eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End QcX1.
Module QcX2.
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
Import Qas QdE Qdv QQ Qab Qf1 QN Qat Qae Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QkO QcX1 QcSO Qb2 Qa2 Qui.
Section Frame.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered:= (Yfw dir lo(w2n tx)owns).
Lemma YOh(s t:state 64 F):mapped s ->covered s -> (forall h,Yn s h ->exists top,Yn t top/\w2n h<=w2n top) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,owns b len ->lo<=w2n b ->w2n b+len<=w2n tx ->forall a,YC b len a ->memory t a=memory s a) ->covered t.
Proof.
intros M Read Grow Dom Byte A I Keep.
pose proof Read as(h&parts&records&zones&ix&Ptr&Frozen&Span).
destruct(Grow h Ptr)as(top&End&G).
refine(covered_step dir lo(w2n tx)owns s t h top parts records zones ix Read Frozen M Ptr End G Dom Byte A I _).
intros b len P;destruct(Span b len P)as(O&L&H);exact(Keep b len O L H).
Qed.
Theorem YiZD(a ep:state 64 F)bs pl rows n bo arr log buf msg fence first frames floor:mapped a ->Yaw a ->YbX bs tx log bo arr floor ->YfZ bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(QdE.epilogue_call,a)=(None,ep) -> (forall b len,owns b len ->88<=w2n b/\24<=len) ->covered a ->covered ep.
Proof.
intros M Links Bounds Storage Epi Sizes Read.
destruct(evaluate_invariants _ _ _ _ Epi)as(Dom&_&Byte&_).
refine(YOh a ep M Read _ Dom Byte _ _ _).
- intros h H.
pose proof Storage as((ws&item&_&_&_&hp&_&_&_&Q&_&Max&_) &_).
unfold Yn in Q,H;rewrite H in Q;injection Q as<-.
destruct(YiNZ a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Bounds Links Storage Epi)as(_& (_&_&_&Lift) &_).
destruct(Lift(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top&Stop&G&_).
exists top;auto.
- refine(YbN _ _(YbK _ 18)_ _ a ep _(proj1 M)Epi);vm_compute;reflexivity.
- refine(YbN _ _(YbK _ 18)_ _ a ep _(proj1 M)Epi);vm_compute;reflexivity.
- intros b len O _ Hi;destruct(Sizes b len O)as(L&Size).
exact(YiZC a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Storage Epi b len L Size Hi).
Qed.
End Frame.
End QcX2.
Module QcX3.
Import Qaq.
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
Import Qas QQ Qab QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QkO QcX2 Qac SiteTracker Qcu QjD QbRQ QbRO Qbj QM2.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered:= (Yfw dir lo(w2n tx)owns).
Lemma YiZE(s x:state 64 F):mapped s ->mapped x ->be x=be s ->memory x=memory s -> (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) ->covered s ->covered x.
Proof.
intros M X Byte Mem Keys C.
refine(YOh dir tx lo owns s x M C _(eq_trans(proj2 X)(eq_sym(proj2 M)))Byte _ _ _).
- intros h H;exists h;split;[unfold Yn;rewrite Keys by discriminate;exact H|lia].
- apply Keys;discriminate.
- apply Keys;discriminate.
- now rewrite Mem.
Qed.
Definition YiZF(en:state 64 F):=forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->covered mid.
Lemma YiZG(en x:state 64 F)site f args:mapped en ->covered en ->YiZF en ->f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success" ->lreach Qcu.finish_body en site x ->YN site f args ->covered x.
Proof.
intros M C Pre K At Here.
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbj.reached_byte_order _ _ _ _ Path)as Byte.
assert(Step:forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->memory x=memory mid -> (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k) ->covered x).
{ intros sn mid Lex E Ch Run Mem Keys.
assert(S:mapped sn)by(change(mapped(Yj sn));now rewrite E).
refine(YiZE mid x(YI _ _ _ _ Run S)X _ Mem Keys(Pre sn mid Lex E Ch Run)).
rewrite Byte,(QM2.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)). }
destruct K as[->| ->].
- destruct(Yg7P en x site args At Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
+destruct(Yg7Q en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&_&Keys& -> &_).
exact(Step sn mid Lex E Ch Run Mem Keys).
+exact(YiZE en ds M X Byte Mem Keys C).
- destruct(Yg7S en x site args At Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
+destruct(Yg7T en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&_&Keys& -> &_).
exact(Step sn mid Lex E Ch Run Mem Keys).
+exact(YiZE en ds M X Byte Mem Keys C).
Qed.
End Switch.
End QcX3.
Module QcX4.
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
Import QcA Qcy Qau Qa0 Qat Qfw Qae QaK QaT Qa8 QQ QT QJ QZ QaP Qb2 QkK Qel Qbi Qit QdB Qbl QbC Qdi Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit QeG QQ Qab QJ QaK Qat Qae.
Open Scope N_scope.
Import Qbi Qbl QbC Qdi Qa0 Qa8 Qqv Qln Qkx Qaz3 QeG QayD QkK Qel.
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
Import QdB Qb2 Qas QkK QT Qel Qkx QQ Qab QcSQ QcB QjN Qat Qau Qae Qa8 QaK Qcy QcA.
Import Qfh Qln.
Open Scope N_scope.
  Theorem YiZH {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix:mapped s ->Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YHs s bs tx msg fence first hp old fresh warm owns -> (forall a,YiJ bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->YrD s dir ceiling more others zs ix -> (forall b len,YeK s hp dir more others zs b len \/YV ix b len ->forall a,YC b len a ->memory t a=memory s a) ->Ym6 t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&os&fs&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway) (Ptr&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow Accounts Key Dom Byte(m&Alt&AltLimit&Id&Live)Keep.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybi s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(YhX s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(YhX s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }
pose proof(proj1 Alt)as A;unfold Yn in A;rewrite Ptr in A;injection A as<-.
assert(ix=index).
{ refine(Ya9 s hp hp ix index(YaQ _ _ _ Live) (YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(YhZq parts records others zones)as Shrink.
set(common:=fun v=>records v/\others v).
pose proof(YhZp s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,YeK s hp dir parts common zones b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(YwP s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
pose proof(Yp7 s t hp top dir parts parts common zones Both M Dom Byte Stop Grow(or_introl eq_refl)Accounts Pieces)as Dt.
exists top,parts,common,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact(Ylx s t hp top _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeM7 s t hp top r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Cold;right;left.
unfold YC;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*split;[intros r I b len P;exact(Shrink b len(Sep r I b len P))|].
split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(YeM7 s t hp top index Ready Grow Dom Byte(fun b len a S=>Keep b len(or_intror S)a)).
-- split;[exact Apart|split;[exact Scratch|split]].
++intros b len P;exact(Shrink b len(Safe b len P)).
++split.
**destruct Floor as(L&R&Z);split;[exact L|split].
--- intros ad[AA _];exact(R ad AA).
--- intros ad k b len[AA _];exact(Z ad k b len AA).
**split;[exact(N.le_trans _ _ _ Bound Grow)|split].
--- destruct Regions as(C&D&E&G&I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
--- exact(conj(Shrink _ _ Registered)IndexAway).
Qed.
End QcX4.
Module QcX5.
Import Qb2 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit QeG QQ Qab QJ Qat Qae Qad.
Open Scope N_scope.
Import Qbi Qbl QbC Qdi Qa0 Qa8 QaQ QaT.
Import QcX4 QkO QcS9 Qaz3 QcB Qco QbOU.
Lemma YiZI {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:YHs s bs tx msg fence first hp old fresh warm owns ->forall(t:state 64 F)stop,Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Ylx s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem YiZJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent:mapped s ->YHs s bs tx msg fence first hp old fresh warm owns ->YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yaw s ->Yfw dir(w2n arr+128) (w2n tx)owns s ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yfyy bs tx msg((old++fresh)++warm)parent fence a ->memory t a=memory s a) ->YbE t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw t.
Proof.
intros M Layout(_&Cat)Links(h&parts&records&zones&ix&Ptr&Frozen&Span)End Al Grow Keys Dom Byte Keep.
pose proof Layout as(H&_&_&_&Fit&_&_&_&Bs&Ts&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Cold:forall a,YiJ bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep;left;left;left.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+refine(YiZI s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;apply Keep;left;left;now left.
+refine(YiZH s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
*cbn;tauto.
*cbn;tauto.
*intros b len P a C;apply Keep;right;pose proof(Span b len P)as(_&_&Hi).
unfold YC in C;lia.
- exact(YiMf s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End QcX5.
Module QcX6.
Import QeY QcWc QeG Qaz3.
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
Import Qbw QJD QbOU Q97 QT QU QcF Qmo Qao QaG QbRQ QqO QaU QUD QQ Qjh QB6 QdK Q8U Qaq QJ Qnt QcB QN SiteTracker QbAL Q8T QPy Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcn QcQY.
Import extra.
Import SourceSemantics.
Import QaC QfJ Qb3 Qas QbK Qiv QT1 Qkf QaK Qay QaT.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Lemma YiZK(u z:state 64 F)child parent ls rv hp old fresh warm:let en:=set_locals ls(dec_clock u)in mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Ya en(strlit "child")child ->YF u parent ->empty_word u ->YeZ u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YiXx bs tx msg fence first u parent ->YHs en bs tx msg fence first hp old fresh warm owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached Ydm u(Yh guestFn_incorporate_child_on_success)en ->evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall watch,Yfyy bs tx msg((old++fresh)++warm)parent fence watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles(previous&rest&Pl&Cur&Pk&C&Logs)Rows Cover Visit Run.
assert(Stack:Ya7 u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:Yew u parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Stack Handles).
assert(L:YYq u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr&Al&Max&_).
refine(YrW en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm _ Ptr Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
destruct Rows as(H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
unfold Yg0;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready&Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yfz2 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first parent previous Fr Pk FM ltac:(change(w2n hp<=scratchStart)in Limit;lia)Logs)as(Own&Floor).
destruct(Y9y u child parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first((parent,previous)::rest)C(or_introl eq_refl)Pk M Fr Gap Ch I Own Floor hp old fresh warm L)as(Log&Union).
set(R:=Yfyy bs tx msg((old++fresh)++warm)parent fence).
assert(Entry:Yjl en parent R).
{ destruct Log as(l&data&count&cap&Slot&Vec&Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(Yf6X u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf6f u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YB8 parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Early].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all:change(w2n hp<=scratchStart)in Limit;split;[intros i J;apply Yq3;[exact Fr|cbn in J;intuition lia|lia]|apply Yq3;[exact Fr|lia|lia]]. }
exact(Yf70 u en z parent child hp rv R M Visit Fr Gap(proj1(proj1 I)) (proj1(proj1 I))Ch' Ptr Limit Band(or_introl(or_intror eq_refl))Away Entry Union Run).
Qed.
End Body.
Import QbB2 Q91 QcB QaK Qau QQ QG QN QJ Qac Qaq SiteTracker QU QcF Qao QaP QT.
Open Scope N_scope.
Import QbAC Qbr QaG Qmo Qag QbAL QRn QPy Q92.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yf6S).
Local Example YfBt:arena_check Yf6T success=true/\ forallb(fun key=>forallb(Qag.entry_ok key merge_allow)(functions guestAst) &&Qag.keeps_key key merge_allow success)YfBd=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcWc QcX5 QkO QcWd Qtp Qh8 QbJ QeY Qaz3 Qkf.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Lemma YiZL(en x z:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r:YFo en child rec parent prev -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YD bs)+59<=w2n tx ->lreach(Yh guestFn_finish_child)en site x ->YN site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YbE call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw call ->Yfw dir(w2n arr+128) (w2n tx)owns call ->forall ev,YF x ev -> (YH ev ->YiXx bs tx msg fence first x ev) ->YiMm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet.
destruct Facts as(_&_&_&ew&_&_&_&_&_&M&Ev&Cur&_&Slot&_&Placed&Low&High&_&_&_&_&_&_&_&Emp&_).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(YrR _ _ _ _ _(Yaa _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:Ya x(strlit "child")child/\YF x parent/\site=Ydm).
{ destruct(Yg7S en x site args Lex Here)as[Arm|(ds&P&_&Switch&_& -> &Eq)].
- destruct(Yg7T en x site args Lex Here Arm)as(sn&mid&ds&v&_&_&_&_&P&_&Switch&_& -> &Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YVm en ds P);exact Ev.
- split;[unfold Ya;rewrite(YVm en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch&Actual& ->).
unfold YF in Actual,Active;rewrite Actual in Active;injection Active as<-.
destruct Here as(_& <-).
destruct(YcN x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=success)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs&A&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm&_).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:YeZ x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya4 call x bs tx msg fence first eq_refl _(Yd3 call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(YvB x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycc call x eq_refl(proj2 R))KeyGap).
- split.
+exact(Yi23 x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi23 x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&L).
change(YHs call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Lim&_).
assert(Gap:w2n child+280<=w2n parent)by lia.
assert(Visit:reached Ydm x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(Yf6U success call z hp _(proj1 YfBt)Mx H Al Lim Body Logic.I)as(top&Stop&Align&Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(YiZK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm Mx Placed Gap Ch Name Actual Empty Handles(Packet Placed)L Cover Visit Body)as Keep.
split.
2:{ intros a LowA;apply Keep;right;pose proof L as(_&_&_&_&F&_);lia. }
refine(YiZJ call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent Mx L(proj1 R) (proj2 R)Reads Stop Align Grow _ Dom Byte Keep).
- intros key I;pose proof(proj1(forallb_forall _ _)(proj2 YfBt)key I)as OK.
apply andb_true_iff in OK as(Closed&Check);exact(Qag.Yap key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body).
Qed.
End Body.
End QcX6.
Module Qq8.
Import QcI Qbq Qa4 QeU Qaq.
Import Q2I QOP QzL SiteTracker Q7R QcSA QCc QQn.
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
Import Qui QXd Qas Qgj QdE QU Qdv Qcu QfK FrameIterationWork Qa4 QaU QaR QQ QaH Qac Qb5 QJ Qab QcSO QcWd QcWl Qlr Qnt QhP Qha QcQX QfY Qf1 QcB QN Qco.
Import QG QcWu Q63 Qao Qbs QaG QT QcWr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
  Definition YiZM f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "rollback_child_access") ||bool_decide(f=strlit "incorporate_child_on_success").
Lemma YiZN f:finish_allow f=true ->YA8 f=finish_other ->f<>strlit "state_restore" ->f<>strlit "create_finish" ->YiZM f=true.
Proof.
assert(Test:List.forallb(fun g=>match YA8 g with|finish_other=>bool_decide(g=strlit "state_restore") ||bool_decide(g=strlit "create_finish") ||YiZM g|_=>true end)finish_names=true)by(vm_compute;reflexivity).
unfold finish_allow;rewrite List.existsb_exists;rewrite List.forallb_forall in Test.
intros(g&In&E)Class A B;apply bool_decide_spec in E;subst g.
specialize(Test f In);rewrite Class in Test.
apply orb_true_iff in Test as[T|T];[|exact T].
apply orb_true_iff in T as[T|T];apply bool_decide_spec in T;contradiction.
Qed.
Definition YiZO(en:state 64 HostMemory.HostMemory)lower:=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcu.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->G call ->match YA8 f with|finish_other=>YiZM f=true ->forall ev,YF x ev ->if bool_decide(f=strlit "set_retdata")then args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->Yg6P bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev else if bool_decide(f=strlit "rollback_child_access")then(~exists kid,Ya call(strlit "child")kid/\YJx(memory call)kid 168 264/\YJx(memory call)kid 176 272) ->YiMl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z else ~Yeth call ev ->YiMm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call|finish_stack=>forall ev,YF x ev ->Yd8s x ev|finish_copy=>YetO x args|_=>True end.
Lemma YiZP start pre a ep en lower:mapped a ->Yj pre=Yj a ->YbZ start pre ->YkQ a ep ->eval ep YlK=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->mapped en ->YiZO en lower ->YiMp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Proof.
intros Ma Same Bank Protected Kind Entry M Sites.
pose proof(Ypz pre a en(Ynr pre a(eq_sym Same)) (Ypz a ep en Protected(Ynr ep en Entry)))as Through.
destruct(Y0F start pre ep en Bank Kind Entry Through)as(child&rec&parent&prev&kind&pm&rest&Chain&Link&_&Fc&_&_&_&Fp&_&Act&Cur&Par&_).
intros site f args x body ls rt r z Pick Lex Here Enter call Eval End Time.
destruct(YfQM en x site child rec parent(proj1 M)Act Cur Par Fc Fp Lex)as(ev&Ev&Fr).
pose proof(Sites site f args x body ls rt r z Pick Lex Here Enter Eval End Time)as Site.
unfold YQv;destruct(YA8 f)eqn:Class;try exact Logic.I.
- intro R;exists ev;exact(conj Ev(conj Fr(Site R ev Ev))).
- exact Site.
- intros Diff No;pose proof(YiZN f Pick Class Diff No)as Allowed.
unfold YiMn.
pose proof(fun R=>Site R Allowed ev Ev)as S.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+intros R;exists ev;exact(conj Ev(conj Fr(S R))).
+destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Undo.
*intros Snap R;exact(S R Snap).
*unfold YiZM in Allowed;rewrite Ret,Undo in Allowed;cbn in Allowed;rewrite Allowed.
intros R;exists ev;exact(conj Ev(conj Fr(S R))).
Qed.
Definition YiZQ(start s ep:state 64 HostMemory.HostMemory)lower:=forall pre,live_history L s pre ->Yan Yar pre=true ->lower+1<=clock pre ->YhT start s bs pl rows n bo arr tx log buf msg fence first L pre ->forall en r z,reached Ygg ep Qcu.finish_body en ->child_run YHQ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->Yj en=Yj ep ->YkQ pre en ->mapped en ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->YiZO en lower/\Ycr z.
Lemma YiZR start s a ep lower:mapped s ->reached driver s Ybo a ->YbX bs tx log bo arr floor -> (forall x,live_history L s x ->Yan Yar x=true ->lower+1<=clock x ->YhT start s bs pl rows n bo arr tx log buf msg fence first L x) -> (forall u,YdU L s u lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first u frames) ->YdU L s a lower ->L a ->evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->YiZQ start s ep lower ->YiMr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M At Geo Heads Stored Origin Live Epi Kind Inputs en r z Here Edge Entry Run End Time Ge.
destruct(Stored a Origin)as(frames&Head).
destruct Origin as(pre&Past&On&Cut&Same&Hist).
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(Heads pre Hist On Cut)as Ready.
destruct(YiNZ a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Geo(proj2(proj1 Live))Head Epi)as(_&Protected&_).
pose proof(Ypz pre a en(Ynr pre a Same) (Ypz a ep en Protected(Ynr ep en Entry)))as Through.
pose proof(path_mapped _ _ _ _(YI _ _ _ _ Epi Ma)Here)as Men.
destruct(Inputs pre Hist On Cut Ready en r z Here Edge Entry Through Men Run End Time Ge)as(Writers&Stack).
exact(conj(YiZP start pre a ep en lower Ma(eq_sym Same) (proj1(proj1 Ready))Protected Kind Entry Men Writers)Stack).
Qed.
End Driver.
End Qq8.
Module QcX7.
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
Import QPP SiteTracker QFg QeL QsL QjD QuO QzF Qmo QC5 QZ Qao QaG Qaq QQ QN QT QJ Qac.
Import QTK QtH Qh8 Qab.
Import Q4t.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbR2.
Import mlstring.
Import ListNotations.
Lemma YiZS {F}(ds a b c:state 64 F)parent ev:mapped ds ->YF ds parent ->YH parent ->Yl ds parent 216=panSem.Word(n2w 0) ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent ->evaluate(YWO,a)=(None,b) ->evaluate(Yqy,b)=(None,c) ->YF c ev ->Yl c ev 216=panSem.Word(n2w 0).
Proof.
intros M A Fr Zero Roll Keep Merge Refund Ev.
assert(Acc:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YI _ _ _ _ Roll M)as Ma.
pose proof(pre_keys Yiw _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys YoR _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(YfRp a c parent None(proj1 Ma)(YJj _ _ _ Ka A)Fr Acc)as Pc.
pose proof(YJj _ _ _(YfS2 _ _ _ Ka Kc)A)as E.
unfold YF in E,Ev;rewrite E in Ev;injection Ev as<-.
rewrite(Pc 216 ltac:(cbn;tauto)),(Keep 216 ltac:(cbn;tauto));exact Zero.
Qed.
  Lemma YiZT {F}(fin x:state 64 F)site args rec parent ev:mapped fin ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yl fin rec 0=panSem.Word parent ->YH parent ->Yl fin parent 216=panSem.Word(n2w 0) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Yiw,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yeo ds ->memory ds=memory fin ->evaluate(Ydm,ds)=(None,a) ->parent_fields ds a parent) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yl mid parent 216=panSem.Word(n2w 0)) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yeo ds ->evaluate(Yiw,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)fin site x ->YN site(strlit "set_retdata")args ->YF x ev ->args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->Yl x ev 216=panSem.Word(n2w 0).
Proof.
intros M Cur Word Fr Zero Roll Merge Creation CRoll At Here Ev Nonliteral.
destruct(Yg6K fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys&Pre)].
- destruct(Yg6M fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Pre).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea& -> &Hq)].
+pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Ms.
refine(YiZS(set_var(strlit "empty")v ds)a b c parent ev(conj(proj1 Ms)(proj2 Ms)) (F7 rec parent Cur Word)Fr _ Ea(CRoll ds v a F5 Ea)Eb Ec Ev).
change(Yl ds parent 216=panSem.Word(n2w 0));unfold Yl;rewrite F6;exact(Creation sn mid F1 F2 F3 F4).
+rewrite Hq,creation_set_retdata_shape in Here;destruct Here as(_& <-);contradiction.
- pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Md.
assert(Z:Yl ds parent 216=panSem.Word(n2w 0))by(unfold Yl;rewrite Mem;exact Zero).
destruct Pre as[(a&b&c&Ea&Eb&Ec& -> &Hq)|(a&Ea&Pa& -> &Hq)].
+exact(YiZS ds a b c parent ev Md(EvF rec parent Cur Word)Fr Z Ea(Roll ds a Pds Mem Ea)Eb Ec Ev).
+pose proof(pre_keys Ydm _ _ _(proj1 Md)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YJj ds a parent Ka(EvF rec parent Cur Word))as E.
unfold YF in E,Ev;rewrite E in Ev;injection Ev as<-.
rewrite(Merge ds a Pds Mem Ea 216 ltac:(cbn;tauto));exact Z.
Qed.
End QcX7.
Module QcX8.
Import Qbq Qa4 Qaq.
Import Q2I SiteTracker QcSA QCc.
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
Import Qui Qas QU QjD Qcu FrameIterationWork Qa4 QaR QQ QaH Qac QJ Qab QcWd Qlr Qnt QhP Qha QfY QcB QN.
Import QG QcWu Qao Qbs QaG QT QcWr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qq8 Qtp.
Local Opaque guestAst.
Import extra.
Import Qh8 QbRO QH5 QuO Qbj QM2 Qbw Qjm.
Local Opaque guestAst.
Lemma YiZU(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args:YFo fin child rec parent prev ->lreach Qcu.finish_body fin site x ->YN site(strlit "rollback_child_access")args ->extra.OPT_MMAP(eval x)args=Some[ValWord child] /\YqK x child/\ YF x parent/\(memory x=memory fin \/exists sn mid,lreach Qcu.finish_body fin YcE sn/\Yj sn=Yj fin/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") /\evaluate(YcE,sn)=(None,mid) /\memory x=memory mid).
Proof.
intros Facts At Here.
destruct Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38).
rename H1 into M,H2 into Ev,H36 into ReadyFin,H37 into ReadyC.
destruct(Yg7P fin x site args At Here)as[Kind|(ds&Pds&Mem&EvF&Keys& -> &Hq)].
- destruct(Yg7Q fin x site args At Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8& -> &Hq).
rewrite Hq in Here;unfold Yiw,Y6V in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ F5))as Md.
assert(Mx:mapped(set_var(strlit "empty")v ds))by exact(conj(proj1 Md)(proj2 Md)).
assert(Chx:FLOOKUP(locals(set_var(strlit "empty")v ds))(strlit "child")=Some(ValWord child)).
{ cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YVm fin ds F5);exact Ev. }
assert(Args:extra.OPT_MMAP(eval(set_var(strlit "empty")v ds))[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite Chx;reflexivity).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Rx:YqK(set_var(strlit "empty")v ds)child).
{ apply(YfsL mid _ child).
- exact F6.
- assert(Msn:mapped sn)by(split;[exact Csn|change(memaddrs(Yj sn)=ordinaryDomain);rewrite F2;exact(proj2 M)]).
change(memaddrs ds=memaddrs mid);rewrite(proj2 Md),(proj2(YI _ _ _ _ F4 Msn));reflexivity.
- change(be ds=be mid);rewrite(reached_byte_order _ _ _ _(Yaa _ _ _ _ F5)),(evaluated_byte_order _ _ _ _ F4).
change(be fin=be(Yj sn));rewrite F2;reflexivity.
- exact(ReadyC sn mid F1 F2 F4). }
refine(conj Args(conj Rx(conj(F7 rec parent H3 H5)(or_intror _))));exists sn,mid;auto.
- rewrite Hq in Here;unfold Yiw,Y6V in Here;destruct Here as(_& <-).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Pds))as Md.
assert(Args:extra.OPT_MMAP(eval ds)[Var Local(strlit "child")]=Some[ValWord child])by(cbn[extra.OPT_MMAP eval];rewrite(YVm fin ds Pds),Ev;reflexivity).
assert(Rd:YqK ds child)by(apply(YfsL fin ds child Mem);[exact(eq_trans(proj2 Md)(eq_sym(proj2 M)))|exact(reached_byte_order _ _ _ _(Yaa _ _ _ _ Pds))|exact ReadyFin]).
exact(conj Args(conj Rd(conj(EvF rec parent H3 H5)(or_introl Mem)))).
Qed.
Lemma YiZV(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt:YFo fin child rec parent prev ->lreach Qcu.finish_body fin site x ->YN site(strlit "rollback_child_access")args ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->let call:=set_locals ls(dec_clock x)in(~exists kid,Ya call(strlit "child")kid/\YJx(memory call)kid 168 264/\YJx(memory call)kid 176 272) ->Ya call(strlit "child")child/\YF x parent/\ exists hp ac sk,Yfs call hp child ac sk/\w2n hp<=w2n child.
Proof.
intros Facts At Here Enter call Diff.
destruct(YiZU fin x child rec parent prev site args Facts At Here)as(Args&Ready&Active&_).
destruct Facts as(_&_&_&_&_&_&_&_&_&M&_).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct Enter as(vs&A0&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm& ->).
rewrite A0 in Args;injection Args as Hm;subst m.
assert(Ch:Ya call(strlit "child")child)by exact Lm.
refine(conj Ch(conj Active _)).
destruct(YfsL x call child eq_refl eq_refl eq_refl Ready)as[Snap|Rows];[|exact Rows].
exfalso;apply Diff;exists child;exact(conj Ch Snap).
Qed.
End QcX8.
Module QcX9.
Import QU Qao Qjm Qb0 QkO QcX4.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qa2 QQ QbDo Qaz Q8e QcB QN Qau Qap QaT Qae Qco.
Open Scope N_scope.
Import QcS9.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem YiZW z rv ch h ac sk:mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ya call(strlit "child")ch ->YH ch ->Yfs call h ch ac sk ->Ybh call ch msg ->Yfw dir lo ceiling owns call ->evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->reg call/\Yaw call ->reg z/\Yaw z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links(p&parts&records&zones&ix&Ptr&Frozen&Span)Run((Tables&Catalog) &Prev).
destruct(YaC YE(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfQi call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)as(_&Post&Keep&_&hp&old&fresh&Layout&Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(YbN key _(YbK key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity. }
split;[split;[exact Post|]|exact(YiMg call z bs tx msg fence first hp old fresh[ac;sk]owns Layout Cold Keys Dom Byte Prev)].
pose proof(proj1 Layout)as HP;unfold Yn in Ptr,HP;rewrite HP in Ptr;injection Ptr as<-.
refine(YiZH call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh[ac;sk]ceiling parts records zones ix M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Frozen _).
- unfold Yn;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End QcX9.
Module QcXA.
Import QcF Qbq Qa4 Qaq QdK.
Import Q2I SiteTracker QcSA QCc.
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
Import QaC Qui Qas QU QjD Qcu FrameIterationWork Qa4 QaU QaR QaH Qac QJ Qab QcWd QkO Qlr Qnt QhP Qha QfY QcB QN Qco.
Import QG QcWu Qao Qbs QT QcWr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qq8 Qtp.
Local Opaque guestAst.
Import extra.
Import Qh8 Qjm.
Local Opaque guestAst.
Import QcX8 QcX9 Qb0 Qjm.
Section Rollback.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Theorem YiZX(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r z:YFo fin child rec parent prev -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Ybh fin child msg ->lreach Qcu.finish_body fin site x ->YN site(strlit "rollback_child_access")args ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->G call -> (~exists kid,Ya call(strlit "child")kid/\YJx(memory call)kid 168 264/\YJx(memory call)kid 176 272) -> (forall sn mid,lreach Qcu.finish_body fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->memory x=memory mid ->Ybh mid child msg) ->Yfw dir(w2n arr+128) (w2n tx)owns call ->owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ exists kid h ac sk,Ya call(strlit "child")kid/\YH kid/\ Yfs call h kid ac sk/\Ybh call kid msg/\G z.
Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Creation Reads.
destruct(YiZV fin x child rec parent prev site args body ls rt Facts At Here Enter Diff)as(Ch&_&h&ac&sk&Rows&_).
destruct(YiZU fin x child rec parent prev site args Facts At Here)as(_&_&_&Source).
destruct Facts as(_&_&_&_&_&_&_&_&_&M&_&_&_&_&Fr&_).
assert(Bs:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Cover;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(L:Ybh call child msg).
{ destruct Source as[Same|(sn&mid&Path&Eq&Local&Run&Same)].
- exact(Yox fin call child msg Same Links).
- exact(Yox mid call child msg Same(Creation sn mid Path Eq Local Run Same)). }
split;[exact Bs|split;[exact Tx|split;[exact Msg|]]].
exists child,h,ac,sk;split;[exact Ch|split;[exact Fr|split;[exact Rows|split;[exact L|]]]].
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(YcN x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(YiZW call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(w2n arr+128) (w2n tx)z rv child h ac sk Mx Bs Tx Msg Ch Fr Rows L Reads Body R).
Qed.
End Rollback.
End QcXA.
Module QcXB.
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
Import QPP SiteTracker QFg QeL QEN Qey QsL QzF QZ Qta Qao Qaq QN QT QJ QU.
Import QTK Qh8 Qab.
Import QSi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YiZY {F}(e u:state 64 F)q args child:FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "rollback_child_access")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yeo ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->Yl u child 160<>panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf2 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(YfsF e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
lazymatch type of P with lreach _ _ _ ?d=>assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(YVm e d P);exact Active)end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
lazymatch type of ATest with eval ?y _=_=>assert(K:Ya y(strlit "child")child)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);change(eval y(Cmp asm.NotEqual(YlC 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;cbn[eval]in ATest;destruct(eval y(YlC 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;pose proof(YmE _ _ _ _(QU.Ybg y _ _(n2w 160)K)E)as W end.
intro Zero;unfold Yl in Zero;rewrite Zero in W;injection W as<-.
injection ATest as<-;vm_compute in Failed;discriminate.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf2 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf2 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
Qed.
End QcXB.
Module QcXC.
Import Qbu Qaa QcF Qbq Qa4 Qaq.
Import Q2I SiteTracker QcSA QCc.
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
Import QaC Qui Qas QZ QU QjD Qcu FrameIterationWork Qa4 QaU QaR QaH QJ Qab QcWd QkO Qlr Qnt QhP Qha QfY QcB QN Qco.
Import QG QcWu Q63 Qao Qbs QT QcWr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qq8 Qtp.
Local Opaque guestAst.
Import extra.
Import Qh8 QbRO Qjm.
Local Opaque guestAst.
Import Qb0 Qjm.
Import QcXA QcXB QcWk Qb8t Q63.
Section Rollback.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Theorem YiZZ(fin x:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r z:YFo fin child rec parent prev -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Ybh fin child msg ->lreach Qcu.finish_body fin site x ->YN site(strlit "rollback_child_access")args ->QJ.entry_call x(strlit "rollback_child_access")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->G call -> (~exists kid,Ya call(strlit "child")kid/\YJx(memory call)kid 168 264/\YJx(memory call)kid 176 272) ->w2n rec<=w2n child ->YLD fin bs tx msg -> (forall sn mid,lreach Qcu.finish_body fin YcE sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->memory x=memory mid ->Yl mid child 160<>panSem.Word(n2w 0) ->YiYE fin mid child rec parent prev[]bs tx msg fence first/\YiYH fin mid bs tx msg child) ->Yfw dir(w2n arr+128) (w2n tx)owns call ->owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ exists kid h ac sk,Ya call(strlit "child")kid/\YH kid/\ Yfs call h kid ac sk/\Ybh call kid msg/\G z.
Proof.
intros Facts Cover Links At Here Enter call Body End R Diff Below Reads Effect Covered.
refine(YiZX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin x child rec parent prev site args body ls rt r z Facts Cover Links At Here Enter Body End R Diff _ Covered).
intros sn mid Path Same Kid Run Mem.
destruct Facts as(_&_&_&_&_&_&_&_&_&_&Active&_&_&_&Fr&_).
destruct(Yg7P fin x site args At Here)as[Kind|(ds&_&Eq&_&_& -> &_)].
2:{ exact(Yox fin mid child msg(eq_trans(eq_sym Mem)Eq)Links). }
pose proof(YiZY fin x site args child Active At Here Kind)as Fail.
unfold Yl in Fail;rewrite Mem in Fail.
destruct(Effect sn mid Path Same Kid Run Mem Fail)as((Keep&_) & [Replay|(Zero&_)]).
2:{ contradiction. }
destruct(Replay Reads)as(_&Cells).
assert(Dim64:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Field:forall i,i=168 \/i=176 ->memory mid(child+n2w i)%w=memory fin(child+n2w i)%w).
{ intros i I;destruct Fr as(L&H&_).
apply Keep;[rewrite Yo by lia;lia|].
intros j J Q;apply(f_equal w2n)in Q;cbn in J;rewrite !Yo in Q by lia;lia. }
unfold Ybh,Y8 in Links|-*;unfold Yl in Cells.
rewrite(Field 168),(Field 176)by auto;rewrite !Cells by auto;exact Links.
Qed.
End Rollback.
End QcXC.
Module QcXD.
Import Qbq Qa4 Qaq.
Import Q2I SiteTracker QcSA QCc QQn.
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
Import Qui Qas QU Qcu FrameIterationWork Qa4 QaU QaR QaH QJ Qab QcWd Qlr Qnt QhP Qha QfY QcB QN Qco.
Import QG QcWu Qao Qbs QaG QT QcWr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qq8.
Local Opaque guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Definition YiZa(en:state 64 HostMemory.HostMemory)lower:=forall site f args x body ls rt r z, (f=strlit "rollback_child_access" \/f=strlit "incorporate_child_on_success") ->lreach Qcu.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->G call ->forall ev,YF x ev ->if bool_decide(f=strlit "rollback_child_access")then(~exists kid,Ya call(strlit "child")kid/\YJx(memory call)kid 168 264/\YJx(memory call)kid 176 272) ->YiMl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns call z else ~Yeth call ev ->YiMm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z call.
End Driver.
End QcXD.
Module QcXE.
Import FrameIterationWork.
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
Import QfJ Qui Qas Qdv QU0 QAI Qa4 Qbq QaR QQ QaH Qac QJ Qab Qb98 Qha QfY Qf1 Qnp QN Qco QdE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb99 Qb0 Qao QhP Qlr QaG Qq8 QcB.
Lemma YiZb {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor child:mapped x ->YbX bs tx log bo arr floor ->Yaw x ->YfZ bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(QdE.epilogue_call,x)=(None,ep) ->YH child ->Ybh x child msg ->Ybh ep child msg.
Proof.
intros M Bounds Links H Run Fc Link.
destruct(YeYE x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(Yox x ep child msg(f_equal memory Eq)Link). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
pose proof(YeY8 x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as Live.
destruct(YMS e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Fe Links)Bounds Live W)as(_&_&High&_&Groups).
apply(Yox last ep child msg(f_equal memory Fl)).
exact(Yf2B e last bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first child Live High Groups Fc(Yox x e child msg(f_equal memory Fe)Link)).
Qed.
Lemma YiZc {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child(Live:state 64 F->Prop)lower:mapped head ->reached driver head Ybo a ->YbX bs tx log bo arr floor ->Yaw a -> (forall x,live_history Live head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall u,YdU Live head u lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first u frames) ->YdU Live head a lower ->(forall x,Yj x=Yj a ->Live x) ->evaluate(QdE.epilogue_call,a)=(None,ep) ->Yj en=Yj ep ->YkQ a ep ->YF en child ->Ybh en child msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act.
destruct(Stored a Origin)as(frames&Data).
destruct Origin as(x&Past&On&Cut&Same&Hist).
destruct(Heads x Hist On Cut)as(_&_&_&J).
destruct(J Past(Prev x(eq_sym Same))a Same)as(_&_&_&_&Warm&_).
destruct Warm as(ev&rec&aa&ak&Fc&_&_& (Ev&_) &_&_&L).
unfold YF in Act,Ev.
change(FLOOKUP(globals(Yj en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as<-.
exact(Yox ep en ev msg(f_equal memory Eq) (YiZb a ep bs pl rows n bo arr tx log buf msg fence first frames floor ev(path_mapped _ _ _ _ M Site)Geo Links Data Epi Fc L)).
Qed.
End QcXE.
Module QoV.
Import QlE Qbq Qa4.
Import Q2I SiteTracker QcSA.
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
Import Qui Qas QZ Qgj QdE QU Qcu QfK FrameIterationWork Qa4 QaU QaR QQ QaH Qb5 QJ Qab QcWd Qlr Qnt QhP Qha QfY QcB QN Qco.
Import QcWu Qao Qbs QT QcWr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qq8 Qtp.
Local Opaque guestAst.
Import QcXD QNB Qq8 Qa4 Qbq.
Lemma actual_child_path {F}(mid ep:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(QdE.epilogue_call,mid)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid YAg=Some(ValWord(n2w 1)))by(cbn[YAg Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached Ybo mid YHV mid).
{ change(reached(If YAg YHV panLang.Skip)mid YHV mid).
eapply reached_child;[apply reached_root|exact(branch_run YAg YHV panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybo mid(Seq QdE.epilogue_call YWQ)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached Ybo mid YWQ ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run YlK YoT Ygg ep(n2w 0)Kind).
Qed.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition finish_rows_inputs(start s ep:state 64 HostMemory.HostMemory)lower:=forall pre,live_history L s pre ->Yan Yar pre=true ->lower+1<=clock pre ->YhT start s bs pl rows n bo arr tx log buf msg fence first L pre ->forall en r z,reached Ygg ep Qcu.finish_body en ->child_run YHQ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->Yj en=Yj ep ->YkQ pre en ->mapped en ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z ->G en ->forall child rec parent prev,YFo en child rec parent prev ->Yl en parent 216=panSem.Word(n2w 0) ->YiZa bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
End Driver.
End QoV.
Module Qrr.
Import Q6Y QYK Qui QcX3 QcX2 QcX6 Qay QcXC QcWk Qb8t Q63 QjD Qkq Qcn QlE QaV Qbq Qa4.
Import Q2I SiteTracker QcSA.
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
Import QaC QfJ Qui Qas QZ Qgj QdE QU Qdv QjD Qcu QfK FrameIterationWork Qa4 QaU QaR QQ QaH Qac Qb5 QJ Qab QcSO QcWd QkO QcWl Qlr Qnt QcKF QhP Qha QfY Qf1 QcB QY QN Qco.
Import QcWu Q63 Qao QaV Qbs QaG QT QcWr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qq8 Qtp.
Local Opaque guestAst.
Import QcXD Qq8 Qa4 Qbq.
Import QcXE QoV QcWd Qjw Qb0 Qiv Qbwz Qb8t QcWh Qb8v.
Lemma YiZd {F}(start head a ep en:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor child slot(Live:state 64 F->Prop)lower:mapped head ->reached driver head Ybo a ->YbX bs tx log bo arr floor ->Yaw a -> (forall x,live_history Live head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first Live x) -> (forall u,YdU Live head u lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first u frames) ->YdU Live head a lower ->(forall x,Yj x=Yj a ->Live x) ->evaluate(QdE.epilogue_call,a)=(None,ep) ->Yj en=Yj ep ->YkQ a ep ->YF en child ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord slot) ->w2n slot<=w2n child/\YLD en bs tx msg.
Proof.
intros M Site Geo Links Heads Stored Origin Prev Epi Eq High Act Cur.
destruct(Stored a Origin)as(frames&Data).
destruct Origin as(x&Past&On&Cut&Same&Hist).
destruct(Heads x Hist On Cut)as(_&_&_&J).
destruct(J Past(Prev x(eq_sym Same))a Same)as(Runtime&_&_&_&Warm&Core&_).
pose proof(head_reads a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(conj(YgQ a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Runtime Core)Warm))as Read.
split.
2:{ refine(Yf1T ep en bs tx msg Eq _).
exact(proj1(YiY7 a ep bs pl rows n bo arr tx log buf msg fence first frames floor(path_mapped _ _ _ _ M Site)Geo Links Data Epi Read)). }
destruct Warm as(ev&rec&aa&ak&Fc&_&Gap& (Ev&Cont&_) &_&_&L).
unfold YF in Act,Ev.
change(FLOOKUP(globals(Yj en))(strlit "ev")=Some(ValWord child))in Act;rewrite Eq in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 High))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as<-.
change(FLOOKUP(globals(Yj en))(strlit "cur_cont")=Some(ValWord slot))in Cur;rewrite Eq in Cur.
change(FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord slot))in Cur.
rewrite(proj1(proj2 High))in Cur by(cbn;tauto);rewrite Cont in Cur;injection Cur as<-;lia.
Qed.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
  Definition YiZe(en:state 64 HostMemory.HostMemory) (lower:N) :=forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->lower+1<=clock mid ->Yfw dir(w2n arr+128) (w2n tx)owns mid.
Definition YiZf(start s ep:state 64 HostMemory.HostMemory)lower:=forall pre,live_history L s pre ->Yan Yar pre=true ->lower+1<=clock pre ->YhT start s bs pl rows n bo arr tx log buf msg fence first L pre ->forall en r z,reached Ygg ep Qcu.finish_body en ->child_run YHQ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcu.finish_body en ->Yj en=Yj ep ->YkQ pre en ->mapped en ->evaluate(Qcu.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z ->G en ->forall child rec parent prev,YFo en child rec parent prev ->Yl en parent 216=panSem.Word(n2w 0) ->Ybh en child msg ->Yfw dir(w2n arr+128) (w2n tx)owns en -> (exists stop,bytes=w2n stop-w2n packet/\YiXz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower) ->YiZe en lower.
Lemma YiZg start head a b ep lower stop sel:Yfw dir(w2n arr+128) (w2n tx)owns a ->w2n(YD bs)+59<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->bytes=w2n stop-w2n packet ->mapped head ->reached driver head Ybo a ->YbX bs tx log bo arr floor -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall u,YdU L head u lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first u frames) ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower+1<=clock b ->YdU L head a lower ->L a ->evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->evaluate(Ygg,ep)=(None,b) ->G ep ->finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns head lower sel -> (forall en z result child rec parent prev,Yj en=Yj ep ->reached driver head Qcu.finish_body en ->mapped en ->Yaw en ->evaluate(Qcu.finish_body,en)=(result,z) ->lower<=clock z ->YFo en child rec parent prev ->forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->evaluate(YcE,sn)=(None,mid) ->lower<=clock mid ->YiYE en mid child rec parent prev[]bs tx msg fence first/\YiYH en mid bs tx msg child) ->YiZf start head ep lower ->finish_rows_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros AtReads KeyGap Cover Len M At Geo Heads Stored Done E Cut Origin Live Epi Kind Arm Ge Body Event Provide pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero.
destruct(Stored a Origin)as(frames&Data);pose proof(path_mapped _ _ _ _ M At)as Ma;destruct(YiNZ a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Geo(proj2(proj1 Live))Data Epi)as(_&Protected&_).
assert(Stable:forall x,Yj x=Yj a ->L x).
{ intros x Same;destruct Live as((R&Links) &ev&slot&Fr&Small&Gap&Stack).
split;[split;[exact(Ygz a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same R)|exact(Ycc a x Same Links)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(Ya7(Yj x)ev slot);rewrite Same;exact Stack.
}
pose proof Facts as(_&_&_&_&_&_&_&_&_&_&Act&Cur&_).
pose proof(YiZc start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child L lower M At Geo(proj2(proj1 Live))Heads Stored Origin Stable Epi Entry Protected Act)as Kid.
destruct(YiZd start head a ep en bs pl rows n bo arr tx log buf msg fence first floor child rec L lower M At Geo(proj2(proj1 Live))Heads Stored Origin Stable Epi Entry Protected Act Cur)as(Rec&Read).
assert(ReadsEn:Yfw dir(w2n arr+128) (w2n tx)owns en).
{ apply(YoC _ _ _ _ ep en Entry).
refine(YiZD dir tx(w2n arr+128)owns a ep bs pl rows n bo arr log buf msg fence first frames floor Ma(proj2(proj1 Live))Geo Data Epi _ AtReads).
destruct(proj1(proj1(proj1 Live)))as(hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low&Size&_);auto. }
assert(Packed:YiXz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower).
{ destruct Origin as(x&Past&Enabled&Tick&Same&H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank&Keys).
pose proof(Yi0f start x a ep en bs tx msg fence first(proj1 Ma)Same Bank(Yi0h bs tx msg fence first x Keys)Epi Kind Entry Protected)as Frames.
unfold L,G in Live,Ge,Gn,H;rewrite Len in Live,Ge,Gn,H.
exact(proj1(Body a b At Done E ltac:(lia) (ex_intro _ x(conj Past(conj Enabled(conj Tick(conj Same H)))))Live ep Epi Kind(actual_child_path a ep Done Epi Kind)Arm Ge en r z Here Edge Entry Run Flow ltac:(lia)Gn Frames)).
}
enough(Prep:YiZe en lower).
{ assert(Advance:forall sn mid,lreach Qcu.finish_body en YcE sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcE,sn)=(None,mid) ->Yfw dir(w2n arr+128) (w2n tx)owns mid/\ (Yl mid child 160<>panSem.Word(n2w 0) ->YiYE en mid child rec parent prev[]bs tx msg fence first/\YiYH en mid bs tx msg child)).
{ intros sn mid Lex E0 Ch R0.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[v|]eqn:K.
- exact(YfQB sn mid v K ltac:(congruence)R0).
- rewrite(proj1 creation_shape),evaluate_eqn in R0;cbn[evaluate_body eval]in R0;rewrite K in R0;discriminate. }
subst mid;split;[exact(YoC _ _ _ _ en sn E0 ReadsEn)|].
intro Nonzero;split;[|left;exact(Yz0 en sn bs tx msg E0)].
split;[intros a0 _ _;exact(f_equal(fun z0=>memory z0 a0)E0)|].
split;[intros key _;exact(f_equal(fun z0=>FLOOKUP(globals z0)key)E0)|].
split.
- intros O X;exists O;split;[exact(YhO en sn _ _ _ _ _ _ E0 X)|auto].
- intros p0 q0 _ b0 len _ addr _;exact(f_equal(fun z0=>memory z0 addr)E0). }
pose proof(YaP _ _ _ _(Yaa _ _ _ _ Lex))as Tm.
rewrite Run,R0 in Tm;cbn[snd]in Tm.
split;[exact(Prep sn mid Lex E0 K Ch R0 ltac:(lia))|].
intro Nonzero.
exact(Event en z r child rec parent prev Entry(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _(actual_child_path a ep Done Epi Kind)Here))Men(proj2 Gn)Run ltac:(lia)Facts sn mid Lex E0 K R0 ltac:(lia)). }
assert(Switch:YiZF dir tx(w2n arr+128)owns en)by(intros sn mid Lex E0 Ch R0;exact(proj1(Advance sn mid Lex E0 Ch R0))).
intros site f args x body ls rt o last[->| ->]Lex Named Enter call Eval End Cost Reg ev Ev.
- assert(B:bool_decide(strlit "rollback_child_access"=strlit "rollback_child_access")=true)by(apply bool_decide_spec;reflexivity).
rewrite B;intro Diff.
refine(YiZZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en x child rec parent prev site args body ls rt o last Facts Cover Kid Lex Named Enter Eval End Reg Diff Rec Read _ _).
+intros sn mid Path E0 Ch R0 _;exact(proj2(Advance sn mid Path E0 Ch R0)).
+exact(YoC _ _ _ _ x call eq_refl(YiZG dir tx(w2n arr+128)owns en x site _ args Men ReadsEn Switch(or_introl eq_refl)Lex Named)).
- assert(B:bool_decide(strlit "incorporate_child_on_success"=strlit "rollback_child_access")=false)by(vm_compute;reflexivity).
rewrite B;intro Nonempty.
pose proof(YoC _ _ _ _ x call eq_refl(YiZG dir tx(w2n arr+128)owns en x site _ args Men ReadsEn Switch(or_intror eq_refl)Lex Named))as ReadCover.
refine(YiZL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en x last child rec parent prev site args body ls rt o Facts Cover KeyGap Lex Named Enter Eval End Reg ReadCover ev Ev _).
intro Placed;unfold G in Reg;rewrite Len in Reg.
exact(Packed site args x body ls rt o last Lex Named Enter Eval End Cost Reg ev Ev Placed Nonempty). }
refine(Provide pre Hist On T Ready en r z Here Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn(ex_intro _ stop(conj Len Packed))).
Qed.
End Driver.
End Qrr.
Module Qou.
Import QuW QcTo QeP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QeO Qgw Qas Qb0 Qdv Qan QaF FrameIterationWork Qa4 QaG QmH QaR QQ QaH Qb6 Qai Qb5 Qfa QJ Qaj QqQ Qok QmB Qlr Qnt QhP Qha Qpr QiW QoF Qrb Qp1 Qja QjB Qjx QcB QbS Qb1 QaQ QN Qgu QG Qa3 Qay Qco.
Import Qqn Qoo QcO QfY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Lemma YiZh input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yif start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall x,reached driver s Yb8 x ->YbF x log) ->Y7 s bs tx msg fence first owns ->YjB s msg owns -> (Yoe(Yc9 s) ->Ypv s bs msg(Yc9 s)) -> (forall child,YF s child ->Ybh s child msg) -> (forall ev,YF s ev ->Ybn s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YnF owns s ->YAV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower -> (lower+1<=clock s ->Yr4 start bs pl rows n bo arr tx log buf msg fence first(Yc9 s)) ->YkO s lower L ->YiN1 start s(lower+1)bs tx msg fence first(payment_history L s) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->YH7(w2n op) ->~(w2n op=71/\YnF owns a) -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\(Ybn a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdU L s a(lower+1) ->L a -> (List.In(w2n op)YfS ->YiGX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->YiLp s(lower+1)bs tx msg fence first L/\ (forall x,live_history L s x ->Yan Yar x=true ->lower+1<=clock x ->YhT start s bs pl rows n bo arr tx log buf msg fence first L x).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch.
destruct(Seeds lower(N.le_refl _))as(Ready&Auth&Prologue&Seed&Light&LaunchReady&Layout&Clean).
destruct(Ycm _ _ _ U P)as(Up&Sp).
split.
- exact(YiN6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch).
- intros x Past On Time.
refine(YiN7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(conj Fuel(conj _ Step))Dispatch x Past On ltac:(lia)).
refine(YiSR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower(fun high H=>proj1(proj2(proj2(proj2(Seeds(high+1)ltac:(lia))))))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D eq_refl Up Sp(YiC _ _ Ready)Auth(Y4U start lower(lower+1)ltac:(lia)Prologue)ltac:(lia) (proj1 Geo)_ _ _).
+destruct Geo as(_&A&B&C&_);lia.
+intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))).
+intros high H Pair Heads Pass.
refine(YiWO input ctxt s0 k s lower high bs pl rows n bo arr tx log buf msg fence first floor owns _ D At H Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady Pass(YiXS input ctxt s0 k lower high s bs pl rows n bo arr tx log buf msg fence first floor _ D Layout Up Sp Clean At H Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))).
intros z((R&Link) &_).
exact(conj(proj1 R)(conj(Yex z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
Qed.
End Driver.
End Qou.
Module QcXF.
Import Qji QcQq QcP1 Q7I Qlz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei Qlz QcI QZ Qgz Qcp FrameIterationWork Qa4 Qao QbN Qbq QaR QaH Qbz QC0 Qai Qcn QJ QnF Qlq QJR QN QG Qsf.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QsZ QsV.
Import SiteTracker Qh8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qei QcI QZ Qgz Qcu Qcp FrameIterationWork Qa4 Qao QbN QaP QaX Qbq QaR QaH QC0 Qai Qcn QJ Qab QnF Qlq QcQ0 QcQ2 QJR QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
  Lemma YiZi input ctxt s0 k cut head bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgY start(cut+1) ->YB QG.entry_call start(cut+1) ->YA QG.entry_call start(cut+1) ->YwN start cut ->reached QG.entry_call start driver head ->forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut+1<=clock y ->YbZ start x ->YbH(dec_clock x)y j ->Yvm start x ->Ytb x msg ->Ys2 x bs tx msg fence first ->YuD x -> (YiJ2 start(clock y) ->YiIy start ->YiJw x ->YiJx start x y ->YiJv start x y bs tx msg fence first) ->Yfm x y bs tx msg fence first.
Proof.
intros D start Layout U P Res H x y j Pre On Run Ony Low Bx Step Full Floor Own Order Sites.
assert(Effect:forall child rec parent prev rest,YaH x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya7 y parent prev ->Yei x y parent prev ->Yl y msg 32=Yl x msg 32/\YiI6 x y bs tx msg fence first parent prev rest).
{
intros child rec parent prev rest C Fr Gap St Obs.
destruct(proj2 Full _ _ _ C)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(Saved&_&Callbacks).
pose proof(YiJu input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Low Bx Step)as Support.
destruct(Sites(YiJ3 input ctxt s0 k(cut+1) (clock y)D U P Low) (YiIz input ctxt s0 k D)Saved Support child rec parent prev rest C Fr Gap St Obs Before)as(Target&Paths).
split;[exact Target|]. destruct Paths as[(Span&Pass)| (u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Call&Prefix&Suffix&Pass&End)].
- exact(YiIB x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YiIC x u z y child rec parent prev rest bs pl rows n bo arr tx log builder msg fence first C Floor Own Order Fr Gap Before M Ch I Call Prefix Suffix Pass End).
}
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiF8 input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yei x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaH x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ymd _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaL _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya7 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(_&_&_&Pass&_).
exact Pass.
Qed.
End QcXF.
Module QoQ.
Import QuW QcTo Qac QY Qah QaJ Qou QcXF QcQs Qaw Qcm QbE Qab Qlq Qbq QcQ0 QeP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QeO Qgw Qas Qb0 Qdv Qan QaF FrameIterationWork Qa4 QaG QmH QaR QQ QaH Qb6 Qai Qb5 Qfa QJ Qaj QqQ Qok QmB Qlr Qnt QhP Qha Qpr QiW QoF Qrb Qp1 Qja QjB Qjx QcB QbS Qb1 QaQ QN Qgu QG Qa3 Qay Qco.
Import Qqn Qoo QcO QfY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Lemma YiZj input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YbR start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yif start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall x,reached driver s Yb8 x ->YbF x log) ->Y7 s bs tx msg fence first owns ->YjB s msg owns -> (Yoe(Yc9 s) ->Ypv s bs msg(Yc9 s)) -> (forall child,YF s child ->Ybh s child msg) -> (forall ev,YF s ev ->Ybn s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YnF owns s ->YAV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower -> (lower+1<=clock s ->Yr4 start bs pl rows n bo arr tx log buf msg fence first(Yc9 s)) ->YkO s lower L -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->YH7(w2n op) ->~(w2n op=71/\YnF owns a) -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\(Ybn a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdU L s a(lower+1) ->L a -> (List.In(w2n op)YfS ->YiGX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->YiN1 start s(lower+1)bs tx msg fence first(payment_history L s).
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch.
assert(Map:mapped start)by exact(conj Code(YQ _ _ _ D)).
pose proof(YiN6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
  enough(All:forall(budget:nat)high,lower<=high ->clock s<high+1+N.of_nat budget ->YB QG.entry_call start high ->YA QG.entry_call start high ->YiN1 start s(high+1)bs tx msg fence first(payment_history L s))by exact(All(N.to_nat(clock s))lower ltac:(lia)ltac:(lia)U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- intros x y j Past On Run Next Lx Ly Time.
pose proof(Yay _ _ _ _(Ycl s x Past)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia.
- destruct(Ycm _ _ _ Uh Ph)as(Up&Sp).
pose proof(IH(high+1)ltac:(lia)ltac:(lia)Up Sp)as Earlier.
destruct(Seeds high H)as(Ready&Auth&Prologue&Seed&Light&LaunchReady&Layout&Clean).
assert(Heads:forall x,live_history L s x ->Yan Yar x=true ->high+1+1<=clock x ->YhT start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(YiZh bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s(high+1)D Up Sp(fun h B=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Cut&Same&Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia) (ex_intro _ pre(conj Past(conj On(conj EarlierTime(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Cases:YiLs start s(high+1)bs tx msg fence first L pl rows n bo arr log buf).
{ refine(proj1(YiSP input ctxt s0 k s high bs pl rows n bo arr tx log buf msg fence first L D At Up Sp(YiC _ _ Ready)Auth(Y4U start high(high+1)ltac:(lia)Prologue)ltac:(lia) (proj1 Geo)_ _ _ _ _ _)).
- destruct Geo as(_&A&B&C&_);lia.
- intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry ltac:(lia)))))).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time))).
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yae(Yj a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YF in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as<-;exact Buf.
- refine(YiWO input ctxt s0 k s high high bs pl rows n bo arr tx log buf msg fence first floor owns _ D At(N.le_refl _)Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady _(YiXS input ctxt s0 k high high s bs pl rows n bo arr tx log buf msg fence first floor _ D Layout Up Sp Clean At(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))).
+intros z((R&Link) &_).
exact(conj(proj1 R)(conj(Yex z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
+intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia)X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
intros x y j Past On Run Next(Lx&Hist) (Ly&_)Time Work Bank Keys Done _.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Heads x Hist On ltac:(lia))as(_& (Full&FloorX&Owner&Order) &_&JournalX).
destruct(Yg6 start x bs tx msg fence first Full FloorX Owner)as(Res&Logs).
refine(YiZi input ctxt s0 k high s bs tx msg fence first D Layout Up Sp Clean At x y j Past On Run Next Time Bank Done Full FloorX Owner Order _).
refine(YiK3 start x y j bs pl rows n bo arr tx log buf msg fence first floor Map(Qaw.Yac _ _ _ D) (N.le_trans _ _ _ Sponge Low) (Journal x(Ycl s x Past)) (path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ At(Ycl s x Past)))Bank Full Owner FloorX(proj1(proj2(proj2(proj2(proj2(JournalX Past Lx x eq_refl))))))_(proj2(proj1 Lx))Geo Run Next Done Keys(Cases x y j Past On Run Next Lx Hist Ly Time Work Bank Full FloorX Owner Order Res Logs Done)).
destruct Geo as(_&_&_&Limit&_);lia.
Qed.
End Driver.
End QoQ.
Module Qi8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlR Qhn QeQ Qep Ql6 QcI FrameIterationWork Qa4 QaG Qcm Qbq QaR QQ QaH Qb6 Qai Qaz QJ Qha QmB QN QG Qap Q6y Qar QT Qaw QcWv QaJ Qci QY Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiZk {F}(start head:state 64 F)lower(Live Extra:state 64 F->Prop):=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->live_history Live head x ->Live x ->Live y ->Yrc head(clock y) ->Extra x ->YZ x ->forall base credit,YDy x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgEJ(dec_clock x)y j ->YCn y base/\YFY x y credit.
Lemma YVz {F}(head:state 64 F)lower Live:Yrc head lower ->YkO head lower Live.
Proof.
intros Past x Prefix On Time _ a b _ _ _ _.
destruct(Past x Prefix On ltac:(lia))as(base&n& (G&ev&rec&E&_&Al&_) &Cap).
split;[exists n;split;[exact G|unfold YazO;lia]|].
intros child H;unfold YF in H,E;rewrite E in H;injection H as<-;exact Al.
Qed.
Theorem YiZl input ctxt s0 k head lower Live limit:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yln(Yc9 head) ->lower<=limit -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->limit<clock x ->live_history Live head x/\YgBV x) -> (forall cut,lower<=cut ->YkO head cut Live ->forall x,live_history Live head x ->Yan Yar x=true ->cut<clock x ->YbZ start x) ->YiZk start head lower Live(YbZ start) ->Yrc head limit.
Proof.
intros D start M Root U P Seed Low Earlier Banks Due.
assert(Go:forall n cut,clock head<=cut+n ->limit<=cut ->meter_steps head cut).
{ induction n as[|n IH]using N.peano_ind;intros cut Bound Le.
- intros x y Past On Run Next Time.
pose proof(Yay _ _ _ _(Ycl head y(Qbq.prefix_next head x y Past On Run)));lia.
- pose proof(IH(cut+1)ltac:(lia)ltac:(lia))as Older.
pose proof(YgBK head(cut+1)Seed Older)as Prev.
assert(LocalSteps:YgBM start head cut).
{ apply(YgEM input ctxt s0 k head cut D M Root(fun x Pr On Time=>proj2(Earlier x Pr On ltac:(lia)))).
intros x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(proj1(Earlier y(Qbq.prefix_next head x y Pr On Run)Next ltac:(lia)))as H.
destruct(YiYn Live head x y Pr On Run Next H)as(A&B).
refine(Due x y Pr On Run Next ltac:(lia) (proj1(Earlier x Pr On ltac:(lia)))A B _ Bank Arena base credit Meter Cap j Work Pending).
rewrite Eq;exact Prev.
+destruct(Older x y Pr On Run Next ltac:(lia)base credit Meter Cap)as(m& (Gas&Al) &Max).
split;[exact Al|intros e _ _ _ _;exists m;auto]. }
intros x y Pr On Run Next Time base credit Meter Cap.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
pose proof(Banks(cut+1)ltac:(lia) (YVz head _ Live Prev)x(proj1(Earlier x Pr On ltac:(lia)))On ltac:(lia))as Bank.
pose proof(reached_trans _ _ _ _ _ _ Root(Ycl head x Pr))as At.
pose proof(Ymi start x Yb8 lower M(Yac _ _ _ D)U P eq_refl At ltac:(lia))as Ar.
destruct(LocalSteps x y Pr On Run Next Time Bank Ar base credit Meter Cap)as(Al&Other).
destruct(YgBL start x y credit(path_mapped _ _ _ _ M At)Ar Bank Run(proj1 Meter)Other)as(m&Gas&Max).
exists m;exact(conj(conj Gas Al)Max). }
exact(YgBK head limit Seed(Go(clock head)limit ltac:(lia) (N.le_refl _))).
Qed.
End Qi8.
Module Q77.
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
Import QdB Qb2 Qel Qln Qab QN Qat Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnq QlL Qms QxT Qfh.
Import QJE QsH QEz QBR.
Import QnI QG4 QQ.
  Lemma YiZm {F}(s t:state 64 F)dir bound hp top parts records zones ix:YdG s dir(YRI bound) ->YcW s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->mapped s ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall c l,YeK s hp dir parts records zones c l \/YV ix c l ->forall a,YC c l a ->memory t a=memory s a) ->YdG t dir(YRI bound).
Proof.
intros(h&ps&rs&zs&Old&Read&Idx&Lists)D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold Yn in H,P;rewrite H in P;now injection P).
subst h.
set(req:=Yt6 s hp dir).
pose proof(YML _ _ _ _ _ _ Old)as Mini.
assert(Seen:YrD s dir(w2n bound)ps req zs ix).
{ exists hp;split;[exact Mini|split;[split;[|exact Idx]|auto]].
intros c l J;exact(Read c l(YH0 _ _ _ _ _ _ _ _ _ _ Old J)). }
assert(W:forall c l,YeK s hp dir ps req zs c l ->forall a,YC c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l(or_introl(YH0 _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(YOw s t dir _ ps req zs ix hp top Seen M(proj1 D)Ptr Grow Dom Byte A I ltac:(intros c l[J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))as(stop&New& (R&Ix) &_).
exists stop,ps,req,zs;refine(conj New(conj R(conj Ix _))).
refine(YhZP s t hp dir ps req zs _ _ W).
intros ad J;exact(Lists ad(J _ _ _ Old)).
Qed.
Lemma YiZn(s:S)dir bound:YdG s dir(YRI bound) -> (forall hp,Yn s hp ->w2n bound<=w2n hp) ->YiB s(Yc2(YRI bound)).
Proof.
intros(h&ps&rs&zs&D&Read&Idx&Lists)Low hp name Ptr G.
rewrite(proj1(proj2 D))in G;injection G as<-.
specialize(Low hp Ptr).
assert(Ext:forall p k,YRI bound p k ->Yc2(YRI bound)hp p k).
{ unfold Yc2,YRI;intros;split;lia. }
exists h,ps,rs,zs;refine(conj D(conj _(conj _ _))).
- intros p k J;exact(Ext p k(Read p k J)).
- intros ix N R p k J;exact(Ext p k(Idx ix N R p k J)).
- intros ad J k;exact(YE7 s _ _ ad _ _ Ext(Lists ad J k)).
Qed.
Lemma YiZo(s:S)dir bound:YdG s dir(YRI bound) ->YzR s dir(w2n bound) /\YSQ s dir bound(dimword 64).
Proof.
intros(h&ps&rs&zs&D&Read&Idx&Lists).
split;[exists h,ps,rs,zs;exact(conj D(conj Read Idx))|].
exists h,ps,rs,(YHR zs(fun _ _=>YRI bound)).
split;[exact(Yhbk s h dir ps rs zs _ D Lists)|].
intros ad j b n Known[_(p&len&Bound&Lo&Hi)].
unfold YRI in Bound;left;lia.
Qed.
End Q77.
Module QcXG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QU QZs QaL QQ Qab Qdl Qb8m QN Qat Qau QbC QcA Q5x.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiZp {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yl s msg 152=Word tab ->YaW s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->YC b len x ->memory t x=memory s x.
Proof.
intros M K Ev Frame Slot G Run b len x Low Size Fit Cell.
destruct(Yd6r s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yj setter));rewrite Input;exact M).
assert(Gs:YaW setter bs tx msg fence first owns)by(change(YaW(Yj setter)bs tx msg fence first owns);rewrite Input;exact G).
destruct Gs as(hp&old&fresh&ws&H&_&Cap&_&_&_&_&_&_&_&_&_&Warm&Gr&_).
destruct(Ybq _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yl setter msg 152=Word(Yq selected))in Field.
assert(Name:Yl setter msg 152=Word tab)by(change(Yl(Yj setter)msg 152=Word tab);rewrite Input;exact Slot).
rewrite Field in Name;injection Name as<-.
assert(I:List.In selected((old++fresh)++ws))by(apply in_or_app;right;rewrite Where;apply in_or_app;right;now left).
pose proof(YaQ setter hp selected(proj1(proj1 Gr selected I)))as Ready.
change(memory(Yj t)x=memory(Yj s)x);rewrite Output,<-Input.
exact(Yf15 setter last hp selected key(n2w 1)rv b len x Ready H Cap Ms T Key V SetRun Low Size Fit Cell).
Qed.
End QcXG.
Module QcXH.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qcq Qbl QZ QhY Qaa Qbh QcTT Qc0 Qbi Qat Qau Qae QcA.
Open Scope N_scope.
Import ListNotations.
Lemma YiZq {F}(s t:state 64 F)bs tx hp old:88<=w2n bs ->w2n bs+80<=w2n hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaD s hp r) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros Low Fit Bl Ready D B Keep.
refine(Y5R s t bs tx hp old D B Bl _ _).
- intros i I;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros r I;pose proof(YaQ s hp r(Ready r I))as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b size Seg)as(L&_&End).
unfold YC in Cell;apply Keep;lia.
Qed.
Lemma YiZr {F}(s t:state 64 F)bs pl rows n bo arr tx:YIA s bs pl rows n bo arr ->Yn s tx ->88<=w2n bs ->w2n bs+80<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,88<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(hp&log&buf&old&r&H&_&_&_&_&_&Bl&Gr&_)Ptr Low Fit.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(YiZq s t bs tx tx old Low Fit Bl(fun q I=>proj1(proj1 Gr q I))).
Qed.
Lemma YiZs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->88<=w2n bs ->memaddrs t=memaddrs s ->be t=be s -> (forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&H&_&_&BT&Th&_&_&Bl&_&_&Gr&_)Ptr Low.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(YiZq s t bs tx hp old Low ltac:(lia)Bl(fun q I=>proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))).
Qed.
Lemma YiZt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->88<=w2n bs ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&H&_&_&BT&Th&_&_&Bl&_&_&Gr&_)Ptr Low D B Keep.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(Y5R s t bs tx hp old D B Bl _ _).
- intros i I;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh&Apart).
pose proof(YaQ s hp r Fresh)as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b size Seg)as(L&_&End).
destruct(Apart(n2w 88)(w2n bs+80-88)b size ltac:(left;do 5 right;split;reflexivity)Seg)as[A|A];change(w2n(n2w 88:word 64))with 88 in A;unfold YC in Cell;apply Keep;lia.
Qed.
End QcXH.
Module QcXI.
Import Qc0 QcTT Qaa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcw QZ QU QZs QaL QQ Qab QcS9 QaS Qdl Qaz3 QaK QN Qat Qau Qjq Qae QbC QcA Q5x Qavj Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiZu {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yl s msg 152=Word tab ->YaW s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(delegated_warm,s)=(None,t) ->Yaw s ->Yaw t/\account_snapshot s t bs tx.
Proof.
intros M K Ev Frame Slot G BsO TxO MsgO Fit Query Run.
pose proof G as(hp&o&f&w&Hp&Al&Cap&B0&T0&F0&F1&F2&Bs&Ts&_&_&_&_&_&Bounds).
destruct(Yd6s s t child tab key bs tx msg fence first owns M K Ev Frame Slot G BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
destruct(Yd6r s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yj setter));rewrite Input;exact M).
assert(Front:YaK(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yn(Yj setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YHF(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yn t top)by(change(Yn(Yj t)top);rewrite Output;exact Pt).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
destruct(YeEZ s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&old&fresh&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(OldPeers:forall r,List.In r(old++fresh) ->Yq r<>tab).
{ destruct(Ybq _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yl s msg 152=Word(Yq selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yq pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yq(old++fresh)++map Yq pre) (map Yq post)(Yq selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
assert(Reusable:Ydd s hp owns((old++fresh)++ws)).
{ split;[|exact(proj2 Full)]. intros r I;destruct(proj1 Full r I)as(R&A).
exact(conj(YaQ s hp r R)A). }
pose proof Updated as(_&_&_&_&_&_&_&_&_&_&_&_&BG&TG&_).
intro Links;split.
2:{ refine(Y5R s t bs tx hp old Domain Byte Bl _ _).
- intros i J;unfold Yl;apply(Kept bs 80 _ BsO);unfold YC.
rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
- intros r I;assert(R:List.In r(old++fresh))by(apply in_or_app;auto).
assert(A:List.In r((old++fresh)++ws))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Reusable r A))|].
intros b len x Seg Cell;exact(Peers r b len x A(OldPeers r R)Seg Cell). }
refine(YiMf s t bs tx msg fence first hp top old fresh ws owns _ _ Top(proj1 Span)BG TG Domain Byte Links).
- unfold YHs;repeat first[assumption|split].
- intros a[B|[T0'|[W|(r&b&len&I&Seg&C)]]].
+exact(Kept bs 80 a BsO B).
+exact(Kept tx 72 a TxO T0').
+apply(Kept fence(w2n first-w2n fence)a MsgO);unfold YC in*;lia.
+exact(Peers r b len a(in_or_app _ _ _(or_introl I))(OldPeers r I)Seg C).
Qed.
End QcXI.
Module Q58.
Import QcXG QcXH Qc0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QacD Qaa QcXI QcQC Qco QacG Qavi Qavk Qvz QwH QaC Qdl Qacc Qas Qao QaL QZs QxD Qae Qcw Qat QT QJ QQ QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Definition YLa {F}(s t:state 64 F)(tx:word 64):=forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YC b len x ->memory t x=memory s x.
Theorem YiZv {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 first ->Yao copied msg 152 first ->YaW copied bs tx msg fence first owns ->YgD copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->Yaw copied ->evaluate(Yld,copied)=(None,last) ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaW warmed bs tx msg fence first owns/\ YgD warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw warmed/\account_snapshot copied warmed bs tx/\YLa copied warmed tx.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Links Run.
pose proof(Ypg copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Low:88<=w2n bs).
{ destruct Warm as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80 BsO)). }
refine(Yd7C copied last child first key bs tx msg fence first owns(fun s=>YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw s/\account_snapshot copied s bs tx/\YLa copied s tx) (fun s=>YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw s/\account_snapshot copied s bs tx/\YLa copied s tx)M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yn mid h)by(unfold Yn;now rewrite Globals).
destruct(YeDb copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))as(G&C).
split;[exact C|split].
2:{ split;[|intros b len x _ _ _ _;exact(f_equal(fun m=>m x)Mem)]. exact(YiZs copied mid bs pl rows n bo arr tx log builder h Group Hp Low Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem)). }
exact(Y8v copied mid bs pl rows n bo arr tx log builder Group G h h Hp TopPtr(N.le_refl _)Domain Byte(fun _ a _ _ _=>f_equal(fun m=>m a)Mem)Links).
- intros s t fee Ms Es Tables Charge(Before&Live&Snap&Hold).
pose proof(Ypg s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
destruct(YeEY s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge)as(Gt&C).
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&Globals&Words).
pose proof G as(hp&os&fs&Ptr&A&Limit&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Charge)as(Domain&_&Byte&_).
split;[exact C|split].
2:{ split.
2:{ intros b len x L Size Fit0 Cell.
refine(eq_trans _(Hold b len x L Size Fit0 Cell)).
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;pose proof Tables as(hh&_&_&_&_&_&Upper&_&_&_&_&HH&_);change(w2n hh<=scratchStart)in Upper;unfold YC in Cell;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Ycg copied s t bs tx Snap(YiZs s t bs pl rows n bo arr tx log builder hp G Ptr Low Domain Byte _)).
intros a _ End;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Y8v s t bs pl rows n bo arr tx log builder G Gt hp hp Ptr Stop(N.le_refl _)Domain Byte _ Live).
intros p a P _ End;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros s t Ms Name Es Ss Field Tables Write(Before&Live&Snap&Hold).
split;[exact(proj2(YeEb s t child first key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(YiZu s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write Live)as(Lt&Step).
split;[exact Lt|split;[exact(Ycg copied s t bs tx Snap Step)|]].
intros b len x L Size End Cell.
exact(eq_trans(YiZp s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write b len x L Size ltac:(lia)Cell)(Hold b len x L Size End Cell)).
- intros s Before;exact Before.
Qed.
End Q58.
Module QcXJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qau QbC Qbi Qa8 QcN Q8z QtD Qlc Qcy Qfk Qbl QTC Qbh Q7s.
Import Qcq QcP QbG QcA QdJ Qg2.
Import Qco QS1 Qhj.
Lemma YiZw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:Ya3 s bs pl rows n bo arr tx log builder ->Yn s hp ->YHM s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->List.In spec(if blk then block_rows++[YaJ]else tx_rows) ->let base:=if blk then bs else tx in record_offset spec+8<=(if blk then 80 else 72) ->Yao s base(record_offset spec)(Yq item) ->YaR s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->Yao t base(record_offset spec)(Yq item) /\YaR t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr Gap BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaV s base)(if blk then block_rows++[YaJ]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybq s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh&Apart).
pose proof(YaQ s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya9 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.
split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell| | |]];unfold base;destruct blk;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply(Yrw t hp stop q Grow);apply(YeU s t hp q R Dom Byte).
assert(O:YdF(YbC bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(YcI s hp _ _ _ _ Contents Base Str b len Seg)as(Low&Len&Roof).
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(Gap hp old fresh Block Tx Group q I b len Seg)as Outside.
unfold YU,Ydl in Outside;apply Keep;lia.
Qed.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma YiZx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:Ya3 s bs pl rows n bo arr tx log builder ->YHM s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx -> (exists hp stop,Yn s hp/\Yn t stop/\w2n hp<=w2n stop) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall h a,Yn s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros Group Gap BoLo ArrLo(hp&stop&H&P&Le)Dom Byte GB GT Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as<-;rewrite Tg in U;injection U as<-.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(Yih s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yl;apply(Older hp _ H);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybq s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(YiZw s t bs pl rows n bo arr tx log builder hp stop false spec r Group H Gap BoLo ArrLo I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YiZw s t bs pl rows n bo arr tx log builder hp stop true _ q Group H Gap BoLo ArrLo Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End QcXJ.
Module QcXK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf QcV Qey QeL QnM QJ SiteTracker QU QQ QN QT QY Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QMB Qaa QaP QbY Qak Qac Qdo Qc7 Qgn QaM Qab QdP QXc Qsi Qsw QJt Qzx QG0 Qdz Qbe.
Definition region_key(env:bool):=if env then strlit "te" else strlit "m".
Definition YiZy(env:bool):=if env then transaction_environment else fresh_message.
Definition region_store env(p:prog 64):=match p with|Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=region_key env) && (w2n off<=?192) |_=>false end.
Definition YiZz env:=binding_before_sites(Yvt(region_key env))(region_store env)Yuf.
Definition Yia0 env:=match YiZz env with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Local Example region_bindings:forall env,YiZz env=Some(DecCall(region_key env)One(YfCQ(YiZy env))[](Yia0 env)) /\ keeps_local(region_key env)(Yia0 env)&&nobind(region_key env)(Yia0 env)=true.
Proof. destruct env;split;reflexivity. Qed.
Local Lemma Yia1 env p:region_store env p=true ->exists off e,p=Store(Op asm.Add[Var Local(region_key env);Const off])e/\w2n off<=192.
Proof.
destruct p;try discriminate;unfold region_store;repeat match goal with| |-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply andb_true_iff in B as(K&N);apply bool_decide_spec in K;subst;apply N.leb_le in N;eauto.
Qed.
Theorem Yia2 {F}(rows v:state 64 F)top frame env p:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows Yuf v -> (forall a,cells frame a ->w2n a+8<=w2n top) ->region_store env p=true ->YdrZ Yuf v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
destruct(region_bindings env)as(Cut&Keep).
destruct(YeYI _ _ _ _ v u p Cut Visit Mark)as(mid&Before&Rest).
pose proof(reached_trans _ _ _ _ _ _ Path(Yaa _ _ _ _(YAH _ _ _ _ _ Before)))as At.
destruct(Yia1 env p Mark)as(off&value& -> &Small).
destruct(Yl9 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)];[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as To.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Enter as(vs&_&Look&_).
destruct(ProofBatch0082.QXc.factory_entries(YiZy env))as(Selected&ps&Fn).
assert(Eq:pc=YfCR(YiZy env))by(eapply(Yak mid _ _ _ _ _ _ _ _ C Fn);exact Look);subst pc.
destruct(YpP ProofBatch0082.QXc.YfCT YjN rows _ _(w2n top)ProofBatch0082.QXc.factory_floor_check(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])To Selected)as(hp&Heap&Old&Limit).
assert(Return:val=ValWord hp).
{ destruct env.
- destruct(new_environment_heap_prefix(set_locals ls(dec_clock mid))last val C Run)as(ptr&P& -> &_);unfold Yn in Heap,P;congruence.
- destruct(YbwK(set_locals ls(dec_clock mid))last val C Run)as(ptr&P& -> &_);unfold Yn in Heap,P;congruence. }
subst val.
pose proof(Yjq _ _ _ _ _ Keep Tail)as Slot.
assert(A:eval u(Op asm.Add[Var Local(region_key env);Const off])=Some(ValWord(hp+off)%w)).
{ apply Ybg;unfold Ya;rewrite Slot;apply YaT. }
assert(Low:w2n top<=w2n(hp+off)%w).
{ rewrite<-(n2w_w2n off),Yo by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct r as[res|].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;cbn[ValWord]in E.
destruct(eval u value);[|injection E as _<-;reflexivity];destruct(mem_stores _ _ _ _)in E;[discriminate E|injection E as _<-;reflexivity].
- exact(Ys6 u z _ _ _(w2n top)(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Path(Yaa _ _ _ _ Visit)))A Low E a ltac:(lia)).
Qed.
End QcXK.
Module QcXL.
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
Import QaX.
Local Lemma lreach_compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End QcXL.
Module QcXM.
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
Import QaP QbY QTQ Qc7 Qgn QaM Qab QXc QWG QcXK.
Definition Yia3(p:prog 64):=match p with|Store(Var Local k)_|Store(Op asm.Add[Var Local k;_])_=>bool_decide(k=strlit "al_addrs") |_=>false end.
Definition Yia4 p:=YdVz p|| (YfCV p|| (region_store true p|| (region_store false p||Yia3 p))).
End QcXM.
Module QcXN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf QcV Qey QeL QnM QJ SiteTracker QU QQ QN QT QY Qad Qae Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QMB Qav QaP QbY Qac Qdo Qc7 Qgn QaM Qab QdP QXc Qsi Qsw QJt Qbe QcXM Qbw.
Definition access_cut:=binding_before_sites(Yvt(strlit "al_addrs"))Yia3 Yuf.
Definition access_tail:=match access_cut with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Local Example YbCd:exists args,access_cut=Some(DecCall(strlit "al_addrs")One(strlit "alloc")args access_tail) /\ keeps_local(strlit "al_addrs")access_tail&&nobind(strlit "al_addrs")access_tail=true.
Proof. eexists;split;reflexivity. Qed.
Local Example access_observer:forallb(YaF(Yvt(strlit "al_addrs"))Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yia5 {F}(rows v u:state 64 F)top p:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows Yuf v ->lreach Yuf v p u ->Yia3 p=true ->exists hp,Ya u(strlit "al_addrs")hp/\w2n top<=w2n hp<=w2n Yy.
Proof.
intros M H Cap Path Visit Mark.
destruct YbCd as(args&Cut&Keep).
destruct(YeYI _ _ _ _ v u p Cut Visit Mark)as(mid&Before&Rest).
pose proof(reached_trans _ _ _ _ _ _ Path(Yaa _ _ _ _(YAH _ _ _ _ _ Before)))as At.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YpP(Yvt(strlit "al_addrs"))YjN rows mid _(w2n top)access_observer(proj1 M)ltac:(pose proof receipt_array_cuts;tauto)ltac:(exists top;split;[exact H|lia])At eq_refl)as(hp&Heap&Old&Limit).
destruct(Yl9 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&_&Tail)].
{ subst p;discriminate Mark. }
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Yez Look)as(size&_&Arg& ->).
destruct(YdX(set_locals ls(dec_clock mid))last size val C Arg Run)as(ptr&Ptr&_&_& -> &_).
change(Yn mid ptr)in Ptr;unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
exists hp;split;[unfold Ya;rewrite(Yjq _ _ _ _ _ Keep Tail);apply YaT|lia].
Qed.
Import Qb2C.
Theorem Yia6 {F}(rows v:state 64 F)top frame rhs:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows Yuf v -> (forall a,cells frame a ->w2n a+8<=w2n top) ->YdrZ Yuf v(fun st=>holds frame(memory st))(Store(Var Local(strlit "al_addrs"))rhs).
Proof.
intros M H Cap Path Cells u z r Visit E Good Held.
destruct(Yia5 rows v u top _ M H Cap Path Visit eq_refl)as(hp&Base&Low&High).
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
exact(proj2(proj2(Yeje u z(Var Local(strlit "al_addrs"))rhs hp a r(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Path(Yaa _ _ _ _ Visit)))Base ltac:(lia)E))).
Qed.
End QcXN.
Module QcXO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qey QeL QnM QJ SiteTracker QU QQ QN QT QY Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaN QaP QbY Qac Qc7 Qgn QaM Qab QdP QXc Qsi Qsw QJt Qbe.
Import QcXN QcXM Qb2E Q7V Q17 Qb2D Qb2C QrD QaW QfC.
Local Example tail_after_access:collect_sites Yia3 YvM=[].
Proof. reflexivity. Qed.
Local Example address_stores:collect_sites Yia3 Yuf=[Ybw7;Ybw6].
Proof. reflexivity. Qed.
Local Lemma Yia7 {F}(en u:state 64 F)array(a:word 64):mapped en ->Ya en(strlit "al_addrs")array ->w2n a<w2n array ->lreach YZg en Ybw6 u ->exists dst,eval u Ybw5=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite address_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad&_)|[Left|(v&Put&Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad&_)|(q&w&Edge&_)];[discriminate Bad|inversion Edge]. }
pose proof(Yejf en v(Var Local(strlit "al_addrs"))_ array M A Put)as D.
pose proof(YCC _ D)as(_&Limit);pose proof(YI _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad&_)|(nkeys&V&Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad&_)|(idx&V&Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as<-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad&_)|[Loop|(z&_&Tail)]];[discriminate Bad| |].
- eapply(Yejm _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite(proj1(Ybm _ _ _ _ Put));exact A]].
+exists 0;split;[apply YaT|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ Yia3 Tail eq_refl)as InTail.
rewrite tail_after_access in InTail;contradiction.
Qed.
Theorem Yia8 {F}(rows v:state 64 F)top frame p:mapped rows ->Yn rows top ->w2n top<=w2n Yy ->reached YjN rows Yuf v -> (forall a,cells frame a ->w2n a+8<=w2n top) ->Yia3 p=true ->YdrZ Yuf v(fun st=>holds frame(memory st))p.
Proof.
intros M H Cap Path Cells Mark u z r Visit E Good Held.
pose proof(ProofBatch0073.QJt.selected_lexical_site _ _ _ _ _ Visit Mark)as Both;rewrite address_stores in Both.
destruct Both as[<-|[<-|[]]].
- exact(Yia6 rows v top frame _ M H Cap Path Cells u z r Visit E Good Held).
- destruct(Yia5 rows v u top _ M H Cap Path Visit Mark)as(hp&Base&Low&High).
destruct QcXN.YbCd as(args&Cut&Keep).
destruct(YeYI _ _ _ _ v u _ Cut Visit Mark)as(mid&Before&Rest).
destruct(Yl9 _ _ _ _ _ _ _ _ Rest)as[(Bad&_)|(pc&ls&rt&val&last&Enter&Run&Sh&Tail)];[discriminate Bad|].
set(en:=set_var(strlit "al_addrs")val(set_locals(locals mid)last))in*.
assert(A:Ya en(strlit "al_addrs")hp)by(unfold Ya in*;rewrite<-(Yjq _ _ _ _ _ Keep Tail);exact Base).
assert(Mm:mapped mid)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Path(Yaa _ _ _ _(YAH _ _ _ _ _ Before))))).
assert(Me:mapped en)by(exact(YI _ _ _ _ Run Mm)).
change(lreach YZg en Ybw6 u)in Tail.
apply(holds_local frame(memory u)(memory z));[|exact Held];intros a Own;specialize(Cells a Own).
destruct(Yia7 en u hp a Me A ltac:(lia)Tail)as(dst&V&Bound).
exact(proj2(proj2(Yeje u z Ybw5 _ dst a r(path_mapped _ _ _ _ Me(Yaa _ _ _ _ Tail))V ltac:(lia)E))).
Qed.
End QcXO.
Module QcXP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QU QN QT Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY Qc7 Qgn QaM Qab QXc.
Import QaW2 Qaj QcZ.
Definition Yia9:=match Yh guestFn_udiv_small5 with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma YiaA {F}(s t:state 64 F)x ret:code s=Yi ->Ya s(strlit "x")x ->evaluate(Yh guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->memory t=memory s.
Proof.
intros C X E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YclH en z v x(n2w 5)C eq_refl eq_refl ltac:(discriminate)Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Ygp no_reads YhH Yia9 eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(f_equal(@fst _ _) (eq_trans R D)).
Qed.
End QcXP.
Module QcXQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QG QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qav Qcb QgF QaP QbY Qak Qc7 Qgn QaM Qab QXc.
Import QUQ Qbg.
Local Example transaction_output_observer:forallb(cut_entry Yim Ywh Yv3)(functions guestAst)=true/\ Yfu Yim Ywh Yv3 QG.entry_call=true/\ Yfu Yim Ywh Yv3 Yaf=false/\ forallb(YaF Ywh Qc7.writer_family)(functions guestAst)=true/\ excludes_site Ywh Qc7.writer_family YtK=true/\ forallb(YaF Ywh YQm)(functions guestAst)=true/\excludes_site Ywh YQm Yqv=true/\ Ywh Yas=false/\Ywh(Seq Yqv YsO)=false/\Ywh Yaf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QcXQ.
Module QcXR.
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
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY Qc7 Qgn QaM Qab QXc.
Definition creation_args:list(exp 64):=[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(increment(strlit "sa")(n2w 0));Const(n2w 1)];Var Local(strlit "ct")].
End QcXR.
Module QcXS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcV Qey QeL QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY QTQ Qc7 Qgn QaM Qab QXc QJt.
Import Qaan.
Inductive account_edit:=credit_balance|replace_balance|bump_nonce|clear_account.
Definition YiaB k:=match k with credit_balance=>guestFn_create_ether|replace_balance=>guestFn_set_account_balance|bump_nonce=>guestFn_increment_nonce|clear_account=>guestFn_clear_account_preserving_balance end.
Definition YiaC k:=Yh(YiaB k).
Definition YiaD(p:prog 64):=match p with Store(Op asm.Add[Var Local k;Const off])_=>bool_decide(k=strlit "a") &&(w2n off<=?48)|_=>false end.
Definition YiaE(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "acct_copy")|_=>false end.
Definition YiaF k:=binding_before_sites YiaE YiaD(YiaC k).
Definition YiaG k:=match YiaF k with Some(Seq _ b)=>b|_=>Skip end.
Local Example edits_checked:forall k,YiaF k=Some(Seq Y00(YiaG k)) /\ keeps_local(strlit "a")(YiaG k)&&nobind(strlit "a")(YiaG k)=true.
Proof. destruct k;split;reflexivity. Qed.
Definition edit_name k:=match k with credit_balance=>strlit "create_ether"|replace_balance=>strlit "set_account_balance"|bump_nonce=>strlit "increment_nonce"|clear_account=>strlit "clear_account_preserving_balance" end.
Definition YiaH f:=existsb(fun k=>bool_decide(f=k))(map strlit["destroy_storage";"get_account";"modify_state_commit"]).
Definition edit_calls f:=YiaH f||bool_decide(f=strlit "acct_copy") ||returning_memory_reader 4 f.
End QcXS.
Module QcXT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QJ Qaq SiteTracker QG QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY Qc7 Qgn QaM Qab QdP QXc.
Import QcXS.
Local Abbreviation YsY:=(Yh guestFn_get_code).
Definition YiaI f:=bool_decide(f=strlit "htab_set").
Local Abbreviation txcheck:=(Yh guestFn_check_transaction).
Definition lookup_table_frames {F} root(start:state 64 F)frame:=YlE root start(fun st=>holds frame(memory st))(fun f=>bool_decide(f=strlit "get_account")) /\ (forall site u args body ls rt,lreach root start site u ->YN site(strlit "get_code")args ->QJ.entry_call u(strlit "get_code")args body ls rt ->YlE body(set_locals ls(dec_clock u))(fun st=>holds frame(memory st))YiaI).
End QcXT.
Module QcXU.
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
Import QcXS.
Local Abbreviation acct:=(Yh guestFn_get_account).
Definition YftC f:=bool_decide(f=strlit "modify_state_commit")||bool_decide(f=strlit "destroy_storage").
Definition commit_body p:=p=Yh guestFn_destroy_storage \/p=Yh guestFn_modify_state_commit.
End QcXU.
Module QcXV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeL QnM QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaP QbY Qc7 Qgn QaM Qab QXc Qsi QJt QbL QaY.
Definition YiaJ(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "keccak256")|_=>false end.
Definition YiaK:=binding_before_sites(Yvt(strlit "txh"))YiaJ Yuf.
Definition hash_tail:=match YiaK with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QcXV.
Module QcXW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaP QJ QN SiteTracker.
Open Scope N_scope.
Definition receipt_writers f:=existsb(fun k=>bool_decide(f=k))(map strlit["calculate_blob_gas_price";"check_transaction";"compute_contract_address";"htab_set";
"keccak256";"process_message_call";"recover_sender_with_chain_id"]).
Local Opaque evaluate Yi guestAst.
End QcXW.
Module QcXX.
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
Import Parameters.
Import QT QaP QJ QaK QN Qat Qau Qae Qa8 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition edit_member {F}(en:state 64 F)x r:=exists hp owns items,Yn en hp/\w2n hp<=w2n Yy/\ Ydd en hp owns items/\List.In r items/\ (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ exists b len,owns b len/\YC b len x.
End QcXX.
Module QcXY.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qd2 QbL Qab QJ QN QhQ.
Import QcXS QjA Qbl Qa0 QaT.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YiaL(xs:list(exp 64)):bool:=match xs with|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=> (bool_decide(g=strlit "ts")&&(bool_decide(off=n2w 8)||bool_decide(off=n2w 24)))|| (bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72)) |Var Local name::_=>bool_decide(name=strlit "t") |_=>false end.
Definition YiaM(p:prog 64):bool:=match p with Call _ f xs|DecCall _ _ f xs _=>YJr f&&negb(YiaL xs) |_=>false end.
Definition YiaN:=Eval vm_compute in call_closure 5000[](map edit_name[credit_balance;replace_balance;bump_nonce;clear_account]).
Definition YiaO f:=existsb(fun k=>bool_decide(k=f))YiaN.
Local Opaque evaluate guestAst Yi.
End QcXY.
Module QcXZ.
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
Import Parameters.
Import QT QaP QJ QaK QN Qau Qa8 Qcq QaT QcXS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YiaP {F}(en:state 64 F)(x:word 64):=exists bs pl rows n bo arr tx log builder, ((88<=w2n x/\w2n x+8<=w2n bs) \/ (w2n bo<=w2n x/\w2n x+8<=w2n bo+72)) /\ (Ya3 en bs pl rows n bo arr tx log builder \/exists msg fence first,Yam en bs pl rows n bo arr tx log builder msg fence first).
End QcXZ.
Module QcXa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QuP.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Local Transparent Yi.
End QcXa.
Module QcXb.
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
Import Parameters.
Import QbJQ Qbl QT QcXZ QcXY QaP QjA Qaq QJ QN Qau SiteTracker QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Definition YiaQ {F}(s:state 64 F)x:=forall en t rv,reached getter s setter en ->evaluate(setter,en)=(Some(panSem.Return rv),t) ->YiaP en x.
Definition getter_sites {F} root(s:state 64 F)x:=forall site u args body ls rt,lreach root s site u ->YN site(strlit "get_account")args ->QJ.entry_call u(strlit "get_account")args body ls rt ->YiaQ(set_locals ls(dec_clock u))x.
End QcXb.
Module QcXc.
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
Import Parameters.
Import SourceSemantics.
Import QasR QT QcXZ QaP QjA Qaq QJ QcXb QN Qau SiteTracker QG QcXT Qsi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation YsY:=(Yh guestFn_get_code).
Local Abbreviation check_body:=(Yh guestFn_check_transaction).
Definition YiaR {F}(s:state 64 F)x:=forall en t rv,reached check_body s setter en ->evaluate(setter,en)=(Some(panSem.Return rv),t) ->YiaP en x.
Definition check_sites {F}(v:state 64 F)x:=forall site u args body ls rt,lreach Yuf v site u ->YN site(strlit "check_transaction")args ->QJ.entry_call u(strlit "check_transaction")args body ls rt ->YiaR(set_locals ls(dec_clock u))x.
End QcXc.
Module QcXd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaP QbM QAL QJ QN SiteTracker QUQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Example transaction_digit_check:Ydsf Ywh=true.
Proof. vm_compute;reflexivity. Qed.
Definition YiaS f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "process_message_call").
End QcXd.
Module QcXe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Q8X Qcx Qcb QawU Qkp QU6 Qag Q7f Qaw Q8c Qan Qbo Qah QaJ QlG Q2a QaM QQ Qd2 QvC Q7u Q6H Q9b QID Qac Qai Qoy Qaf QAL Qc4 QJ Qaj QcXd Q53 QY QN QWf Qgu QG QRK Qae QcXQ QUQ Qak Qx8.
Open Scope N_scope.
Local Abbreviation mark:=(Yfv "sender").
Local Abbreviation price:= (Yfv "price").
Local Definition YiaT:=before_mark price(Ydn false).
Local Definition YiaU:=Eval vm_compute in fwd_iter 22(Qd2.callees YiaT).
Local Definition recovery_member f:=List.existsb(fun g=>bool_decide(f=g))YiaU.
Lemma YiaV:List.forallb(Qag.entry_ok(strlit "ws")recovery_member)(functions guestAst)=true/\ keeps_key(strlit "ws")recovery_member YiaT=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem YiaW input ctxt s0 k pre m p lower world:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->lower<=clock p ->caller_path price Yf4 p(Ydn false)m ->w2n YG<=w2n world ->Yif start world ->FLOOKUP(globals p)(strlit "ws")=FLOOKUP(globals m)(strlit "ws") /\ forall alloc key,caller_path mark YEf alloc(Ydn false)m ->Yn alloc key ->forall a,w2n world<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P Root Fresh Cut Path SB Dig.
assert(Step:reached Yaf pre(Ydn false)m).
{ rewrite Yh83;eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
destruct ProofBatch0076.Q7u.admission_prefix_checks as(First&Slots&Read).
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
assert(Env:@read_env HostMemory.HostMemory ProofBatch0076.Q7u.validation)by(intros f F;unfold ProofBatch0076.Q7u.validation in F;apply bool_decide_spec in F;subst;exact YaeZ).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(Ygp _ Env _ Read _ _ _(proj1 Mp)Before)as Kept.
pose proof(reached_trans _ _ _ _ _ _ Post E)as Rp.
split.
- destruct(YfM _ _ _ _ _ Path)as(zDone&RunZ&Same).
rewrite<-(f_equal snd Same:globals zDone=globals p).
exact(Yap _ _(proj1 YiaV)(YiaT,m) (YJ _ _(proj1 M)_ _ At) (proj2 YiaV)_ zDone RunZ).
- intros al w ToAlloc Ptr x Low EndX.
pose proof(Y07 _ _ _ _ _ _ Head ToAlloc)as ->.
unfold Yn in Ptr;rewrite Hkey in Ptr;injection Ptr as<-.
destruct(Ydsh start pre Ywh Yaf M Base(YHh _ _ D)QcXd.transaction_digit_check eq_refl Root)as(digits&W&Bind&_).
destruct(YS7 _ _ start pre lower QcXQ.transaction_output_observer M Base U P Root ltac:(pose proof(Yay _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(Yay _ _ _ _ Step);lia))as(other&init&Bo&Init&Ptr0&To).
destruct(YeSO start init Yas M Base(YHh _ _ D)eq_refl Init)as(ws&Stable&_).
rewrite(Stable _ _ To)in Bind;injection Bind as<-.
specialize(Dig ws W).
rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post).
lazymatch type of Rb with reached _ _ _ ?st=>destruct(YehB start st post lower hp key x ws M Base U P Rb Run ltac:(pose proof(Yay _ _ _ _ E);lia)Sender Hptr ltac:(lia)ltac:(lia)EndX ltac:(lia) (fun q v V=>Stable _ _(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Step(reached_trans _ _ _ _ _ _ A(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)V))))))as(_&Same)end.
rewrite Same,Mem;reflexivity.
Qed.
End QcXe.
Module Q1R.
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
Import Qcq QS1 Qas QZ Qcc QIm Qp9 Qan Qaa QaM QQ QcFD QR4 Qai Qoy Qc4 QJ QXx QN QG QaT Qae QdJ Qak Qa0 Qiz Qco.
Open Scope N_scope.
Local Opaque guestAst Yi.
Definition YiaX {F}(e:state 64 F):=forall tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->forall h,Yn e h ->w2n tx+72<=w2n h.
Lemma YiaY input ctxt s0 k first pre m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yaf pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Ye0 Yen e(Ydn false)m ->lower<=clock e ->mapped first ->YbT first bo arr pl rows n bs ws ->YeiM start first bs pl rows n bo arr ->Yob start first bo arr ->w2n YG<=w2n pl ->w2n ws+8<=w2n bs ->Ylu bo arr pl rows n bs(fun c=>c=ws)pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YHM m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->YiaX e.
Proof.
intros D start U P At Fresh ToE Time Mf Catalog Receipt Seed Sp Low Initial Ptr Gap.
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws(fun c=>c=ws)D U P At Fresh ToE Time Mf Catalog Receipt Seed Sp(ex_intro _ ws eq_refl)ltac:(intros c ->;exact Low)Initial Ptr Gap ws eq_refl)as(tx&log&buf&dir&floor&key&storage&_&_&_&_&_&_&_&_&_&Layout&_).
destruct Layout as((hp&os&fs&Hp&_&_&_&Bound&_&Ts&_) &_).
intros t Name h H;rewrite Ts in Name;injection Name as<-.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;exact Bound.
Qed.
Lemma YiaZ {F}(e site:state 64 F)bs tx:YemM e site ->YiaX e -> (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->w2n YG<=w2n tx ->FLOOKUP(globals site)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) ->Yaw site ->Yb7 e tx/\(forall h,Yn e h ->w2n tx+72<=w2n h).
Proof.
intros((hp&top&Ptr&_) &_&_&_&Keys)Heap Mem Floor Bs Ts Links.
pose proof(proj1(Links bs tx Bs Ts))as Fields.
rewrite(Keys _(or_introl eq_refl))in Ts.
specialize(Heap tx Ts);split;[|exact Heap].
intros spec tab I Slot;apply(Fields spec tab I).
assert(Fit:record_offset spec+8<=72).
{ cbn[tx_rows List.In]in I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
specialize(Heap hp Ptr).
unfold Yl;rewrite(Mem hp _ Ptr);[exact Slot|rewrite Yo by(pose proof(w2n_lt hp);lia);lia..].
Qed.
End Q1R.
Module QMX.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaC QZ Qdv QwB QaxP Qdj QPR Qvx QaE QAQ Qw8 QII QaL Qbh Qb4f QaK Qaxz Qau QaT QbC Qa0 Qww.
Open Scope N_scope.
Lemma Yiaa {F}(s:state 64 F)hp r:YaD s hp r ->Yep s(Yq r) ->Yao s(Yq r)24(n2w 0).
Proof.
intros(_&_&_&_&_&_&_&_&Shape)Zero.
destruct Shape as[(Lay&_)|(pos&next& (_&root&live&tag& (Tree&_) &Range) &_)].
- destruct Lay as(_&_&_&_&_&_&_&_&_&Count&_);exact Count.
- destruct Tree as(_&_&_&_&_&_& (_&Root) & (_&Alive&_) &_).
unfold Yep in Zero;rewrite Zero in Root;injection Root as<-.
pose proof(Range _ Alive)as B;change(0<0<w2n next)in B;lia.
Qed.
Lemma Yiab {F}(s:state 64 F)tx fresh address tab off:List.Forall2(YaV s tx)tx_rows fresh ->List.NoDup(map Yq fresh) ->Yl s tx 32=Word address ->List.In off[16;48;64] ->Yl s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a/\record_offset a=off/\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[]]]];[exists 1%nat,(Build_record_table 16 20 24 32) |exists 5%nat,(Build_record_table 48 32 32 8)|exists 7%nat,(Build_record_table 64 52 56 8)];repeat split;discriminate. }
destruct Row as(i&a&A& <- &Diff).
destruct(YES _ _ _ i a Tr A)as(u&U& (_&Su) &_).
destruct(YES _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(v&V& (_&Sv) &_).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.
Definition YzY {F}(s:state 64 F)tx log:=YuM s tx log/\exists rn,FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=YbO/\ Yty s log(w2n rn)(fun tab _=>exists off,List.In off[16;48;64] /\Yao s tx off tab).
Theorem Yiac {F}(s:state 64 F)bs pl rows count bo arr tx log builder msg fence first:Yc8 s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n log+YP<=w2n tx ->YbF s log ->storage_before s tx fence ->YzY s tx log ->exists address,YbL s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)[].
Proof.
intros Active Base LogBound(Journal&Cap) (address&_& (_&Addr) &EmptyRoot&Low&_) (History&rn&Count&Limit&Targets).
destruct Active as(hp&old&fresh&warm&Ptr&Al&Lim&Bs&Tx&Fence&Msg&Bound&BsName&Ts&Bl&Tr&Wa&Group&ND&Bounds).
destruct(Ybq s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq&Slot&Width&Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yao s tx 32(Yq outer))in Slot.
assert(address=Yq outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
assert(Zero:Yao s(Yq outer)24(n2w 0))by exact(Yiaa s hp outer(proj1(proj1 Group outer I))EmptyRoot).
assert(Address:w2n log+YP<=w2n(Yq outer))by lia.
destruct(YeJ4 s hp outer(proj1(proj1 Group outer I))Zero)as(Row&Empty&Terminal).
assert(Dir:YnB s tx hp log(n2w 0)outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
assert(NotOuter:forall i,w2n i<w2n rn ->Yl s(YhD log i)0=Word(Yq outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab&key&val&Cell&_&_&off&Member& (_&At)).
rewrite EqI in Cell;injection Cell as<-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(Yiab s tx fresh _ _ off Tr ND(proj2 Slot)Member At eq_refl). }
exists(Yq outer),[];split;[|apply YerN].
exists rn;refine(conj Count(conj Limit(conj _(conj _(conj _(conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _)))))); [lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r[]].
- intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&Key&Old&Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(Y6H s hp _ _ Group)(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_);exact Gr.
- intros p(q&Bad&_);contradiction.
Qed.
End QMX.
Module QcXf.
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
Import Qcx QawU QZ Qag QQw QIm QQ1 Q8c Qan Qaa Qbo QaE Qw8 Qng QaM Qd2 QR4 Qoy QMX QT4 Qa5 QN Qat Qau QRK QaT Qae QdJ Qa0.
Open Scope N_scope.
Local Definition warm_cut:=before_mark YnP Yen.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qd2.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma Yiad:List.forallb(Qag.entry_ok journal_key warm_member)(functions guestAst)=true/\ keeps_key journal_key warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Lemma Yiae {F}(e site:state 64 F):code e=Yi ->caller_path YnP YcQ site Yen e ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key.
Proof.
intros C Path;destruct(YfM _ _ _ _ _ Path)as(t&Run&E).
rewrite<-(f_equal snd E:globals t=globals site).
exact(Yap _ _(proj1 Yiad)(warm_cut,e)C(proj2 Yiad)_ t Run).
Qed.
Theorem Yiaf {F}(e site:state 64 F)tx log:code e=Yi ->caller_path YnP YcQ site Yen e ->YemM e site ->Yb7 e tx ->w2n YG<=w2n log ->w2n log+YP<=w2n tx -> (forall h,Yn e h ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a) -> (forall h,Yn e h ->w2n tx+72<=w2n h) ->YzY e tx log ->YzY site tx log.
Proof.
intros C Path((hp&top&Ptr&Last&Grow&Cap) &_&D&B&_)Fields Low Below Keep Bound(Old&n&Count&Room&Targets).
specialize(Bound hp Ptr);specialize(Keep hp Ptr).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite(Yiae e site C Path).
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhD log i)off=Yl e(YhD log i)off).
{ intros i off Lt Fit.
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YeXg e site tx log hp n top n Ptr Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
+intros off r I S T b len x Seg In.
destruct(YC9 e hp r b len T Seg)as(L&_&H).
pose proof(Yuo e hp r b len(proj1 T)Seg)as Min.
assert(Floor:w2n tx+72<=w2n(Yq r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields(Build_record_table 16 20 24 32)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 48 32 32 8)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 64 52 56 8)_ ltac:(cbn[tx_rows List.In];tauto)S). }
unfold YC in In;apply Keep;lia.
+intros i off Lt H;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
  Lemma Yiag {F}(mid e site:state 64 F)tx log:code e=Yi ->caller_path Ye0 Yen e(Ydn false)mid ->caller_path YnP YcQ site(Ydn false)mid ->YemM e site -> (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->Yb7 e tx ->w2n YG<=w2n log ->w2n log+YP<=w2n tx -> (forall h,Yn e h ->w2n tx+72<=w2n h) ->YzY e tx log ->YzY site tx log.
Proof.
intros C ToE Path Frame Mem Fields Low Before Bound Old.
assert(First:first_before Ye0 YnP(Ydn false)=Some Yen)by(vm_compute;reflexivity).
destruct(Yw0 Ye0 YnP _ _ _ _ _ Path First)as(other&Head&Tail).
pose proof(Y07 _ _ _ _ _ _ Head ToE)as ->.
exact(Yiaf e site tx log C Tail Frame Fields Low Before(fun h H a=>Mem h a H)Bound Old).
Qed.
End QcXf.
Module QJb.
Import Qaf Q1R.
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
Import Qkp QIm Qan QaE Q2a QaM QQ QR4 Qoy Qc4 QJ QMX QcXf Qa5 QG Qae QdJ Qak.
Open Scope N_scope.
Definition Y03 {F}(start site e:state 64 F)lower:=exists pre mid,reached QG.entry_call start Yaf pre/\ evaluate(Qc4.fresh_tx_call,pre)=(None,mid) /\ caller_path Ye0 Yen e(Ydn false)mid/\ caller_path YnP YcQ site(Ydn false)mid/\ lower<=clock e/\YiaX e/\YemM e site/\ (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x).
Definition Yiah {F}(e:state 64 F)tx log:=Yb7 e tx/\(forall h,Yn e h ->w2n tx+72<=w2n h) /\ YzY e tx log.
Lemma Yiai {F}(start site e:state 64 F)lower tx log:mapped start ->Y03 start site e lower ->w2n YG<=w2n log ->w2n log+YP<=w2n tx ->Yiah e tx log ->YzY site tx log.
Proof.
intros M(pre&mid&Root&Fresh&ToE&Path&Time&_&Fr&Keep)Low Before(Fields&Bound&Old).
assert(R:reached QG.entry_call start(Ydn false)mid).
{ rewrite Yh83 in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
exact(Yiag mid e site tx log(YJ _ _(YJ _ _(proj1 M)_ _ R)_ _(cut_path_reaches _ _ _ _ _ ToE))ToE Path Fr Keep Fields Low Before Bound Old).
Qed.
End QJb.
Module QcXg.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QCk Qa2 QU Qaa QbK QQ QKn QyO Qb4G QaQ QN Qae Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yiaj {F}(s t:state 64 F)packet rv bs tx msg fence first owns bytes:owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->empty_word s ->w2n msg+176<=w2n packet ->Y7 s bs tx msg fence first owns ->evaluate(Ytv,s)=(Some(panSem.Return rv),t) ->Yaw s ->Yaw t.
Proof.
intros Owned End M Out Empty AfterMsg Tables Run.
pose proof Tables as(hp&os&fs&warm&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k YrX ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbN k _(YbK k 5)Ytv(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YX4 ->scalar_field[]e).
{ intros d e I;cbn[YX4 List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;reflexivity. }
destruct(YbSC YX4 s t packet rv Out Empty Fields Run)as(_&Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YX4 List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as<- <-;auto. }
rewrite Yo in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
refine(Yf1j s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top(N.le_refl _)AfterMsg(or_introl Owned)_ _ Domain Byte Same);apply Keys;cbn;tauto.
Qed.
End QcXg.
Module QcXh.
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
Import Qa2 QU Qaa QQ QnS QKn QyO Qdl QaQ QN Qae Qbs Qco QavM QavJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yiak {F}(s t:state 64 F)bs tx msg fence first hp stop owns:YaW s bs tx msg fence first owns ->table_heap_frame s t hp stop ->Yaw s ->Yaw t.
Proof.
intros Group[H P A Span B T D E Keep].
pose proof Group as(h&_&_&_&Heap&_&_&_&_&_&Msg&Bound&_).
unfold Yn in H,Heap;rewrite H in Heap;injection Heap as<-.
exact(Yf1j s t bs tx msg fence first hp stop owns hp 0(YAr s bs tx msg fence first owns Group)H P(proj1 Span)ltac:(lia) (or_intror eq_refl)B T D E(fun a Bound _=>Keep a Bound)).
Qed.
Theorem Yial {F}(s t:state 64 F)packet rv bs tx msg fence first(owns:word 64->N->Prop)bytes:owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->Y7 s bs tx msg fence first owns ->evaluate(Yk0,s)=(Some(panSem.Return rv),t) ->Yaw s ->Yaw t.
Proof.
intros Owned End M Out AfterMsg Tables Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k YrX ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbN k _(YbK k 5)Yk0(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ intros a Bound Apart;refine(YeDg s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yo in*by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
refine(Yf1j s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top(N.le_refl _)AfterMsg(or_introl Owned)_ _ Domain Byte Same);apply Keys;cbn;tauto.
Qed.
End QcXh.
Module QJ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import QaC QfJ Qas QZ QT QGe QU Qb4H QbU QbK Qkx QbJ QQ Qbv Qac QJ Qab QcXg QcXh Qb4G QTc Qkq Q7F Qj5 QY QaQ QG Qco.
Open Scope N_scope.
Import alignment.
Definition Yiam {F}(x:state 64 F)msg(base:word 64->N->Prop):=exists key,Yl x msg 16=Word key/\aligned 3 key/\base key 24.
Lemma Yian {F}(x y:state 64 F)msg base:Yl y msg 16=Yl x msg 16 ->Yiam x msg base ->Yiam y msg base.
Proof. intros E(key&Cell&Al);exists key;now rewrite E. Qed.
Import Qfp.
Definition Yqx {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=exists world kb X,Yjn s bs pl rows n bo arr tx log buf msg fence first world kb X.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yiao msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in((child=Yh guestFn_account_deployable/\seed en packet stop) \/ (child=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->registered mid ->Yaw en ->Yiam en msg base ->Yqx en bs pl rows n bo arr tx log buf msg fence first ->Yaw mid/\(child=Yh guestFn_account_deployable ->Yiam mid msg base/\Yqx mid bs pl rows n bo arr tx log buf msg fence first).
Theorem Yiap msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop): (forall s t packet stop,Yj t=Yj s ->bridge s packet stop ->bridge t packet stop) ->mapped start ->empty_word start -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Yiao msg tx log buf dir floor fence first base watch seed bridge ->Yepx start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,let owns:=Yaj base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YdR route msg packet ->reached QG.entry_call start YdR route ->evaluate(YdR,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) -> (forall ls rt,QJ.entry_call route(strlit "account_deployable")YEs(Yh guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route))packet stop) ->Yiam route msg base ->Yqx route bs pl rows n bo arr tx log buf msg fence first -> (forall a b:state 64 F,Yj b=Yj a ->Yqx a bs pl rows n bo arr tx log buf msg fence first ->Yqx b bs pl rows n bo arr tx log buf msg fence first) ->registered route ->registered last/\(Yaw route ->Yaw last) /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Links Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Align Bag0 BagFrame Init.
set(P:=fun s:state 64 F=>registered s/\(Yaw route ->Yaw s) /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,Yj v=Yj u ->P u ->P v).
{ intros u v E(T&L&W);split;[exact(Ygz u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
split;[intro X;exact(Ycc u v E(L X))|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|split;[auto|reflexivity]]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdR route create_branch route).
{ rewrite(proj2 YrY);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yepv route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(reached_trans _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=Yh guestFn_account_deployable/\seed en packet stop) \/(p=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en -> (Yaw route ->Yiam en msg base/\Yqx en bs pl rows n bo arr tx log buf msg fence first) -> (p=Yh guestFn_account_deployable ->bridge mid packet stop/\(Yaw route ->Yiam mid msg base/\Yqx mid bs pl rows n bo arr tx log buf msg fence first)) /\P mid).
{ intros p en mid v Kind To Ev T(Reg&L&W)Al.
assert(ChildOrigin:wrapper_packet_origin start lower p en msg packet).
{ destruct Origin as(site&ls&ret&V&E&R&C&N&Hp&Path);exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ At To)))))))). }
destruct(Calls en mid p v packet stop Kind ChildOrigin(reached_trans _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg)as(Next&R&K).
pose proof(fun X=>Links en mid p v packet stop Kind ChildOrigin(reached_trans _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg R(L X) (proj1(Al X))(proj2(Al X)))as Pair.
split;[intro E;split;[exact(Next E)|intro X;exact(proj2(Pair X)E)]|].
split;[exact R|split;[intro X;exact(proj1(Pair X))|]].
intros a A;exact(eq_trans(K a A)(W a A)). }
change(P last).
refine(Yepw route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(Yepu route packet P Fr Mr Out(fun s=>bridge s packet stop/\(Yaw route ->Yiam s msg base/\Yqx s bs pl rows n bo arr tx log buf msg fence first))mid r(fun u v E H=>conj(FrameBridge u v packet stop E(proj1 H)) (fun X=>conj(Yian u v msg base(f_equal(fun z=>Yl z msg 16)E) (proj1(proj2 H X)))(BagFrame u v E(proj2(proj2 H X)))))Ev Good I _ _ _).
+intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v(or_introl(conj eq_refl(Seed ls rt Enter)))To Ex ltac:(lia)Live(fun _=>conj Align(BagFrame route en eq_refl Bag0)))as(Next&Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(YtR _ en z _(strlit "evm_empty") (YrR _ _ _ _ _(reached_trans _ _ _ _ _ _ Outer To)Empty)Ex).
+intros en z v To Ex T Name(Next&Al)Live;exact(proj2(Use _ en z v(or_intror(conj eq_refl(conj(Name msg Msg)Next)))To Ex ltac:(lia)Live Al)).
+intros en z v To Output E Ex((Tables&Catalog) &L&W).
destruct(Yeps en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Catalog Ex)as(T&C&K);split;[exact(conj T C)|split].
*intro X;exact(Yiaj en z packet v bs tx msg fence first owns _(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Ex(L X)).
*intros a A;exact(eq_trans(K a(Before a A))(W a A)).
- intros post To Ex Output((Tables&Catalog) &L&W).
destruct(Yema post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output Room Tables Catalog Ex)as(T&C&K).
split;[exact(conj T C)|split].
*intro X;exact(Yial post last packet _ bs tx msg fence first owns _(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output Room Tables Ex(L X)).
*intros a A;exact(eq_trans(K a(Before a A))(W a A)).
Qed.
End Creation.
End QJ5.
Module Qra.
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
Import QaC Q0s QmC QcD Qhc QeP Qas QZ Qdv QaE Qer QMX QJ5 Qdl QaQ Qat Qau Qay Qww.
Open Scope N_scope.
Definition Yn0 {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=exists ws item,Yud bs tx msg item/\Ych s ws bs/\Yaz s ws item/\ (forall c k,YV item c k ->YU log YP c k) /\ Y7 s bs tx msg fence first(Ynn ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
Lemma Yiaq {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first(owns:word 64->N->Prop):YaW s bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->sourceBase<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n log+YP<=w2n tx ->YbF s log ->storage_before s tx fence ->YzY s tx log ->Yn0 s bs pl rows n bo arr tx log buf msg fence first ->Yqx s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Tables Sub Base Key Bound Names Cold Journal(ws&item&Loc&Placed&Cache&Gap&Group).
assert(Active:Yc8 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Tables as(h&o&f&w&Ptr&A&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa& (Ready&Pair) &ND&Bounds).
exists h,o,f,w;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact ND|intros b k R;exact(Bounds b k(Sub b k R))]].
intros r I;destruct(Ready r I)as(R&Ap);split;[exact R|].
intros b len c k B C;exact(Ap b len c k(Sub b len B)C). }
destruct(Yiac s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Base Bound Names Cold Journal)as(address&Rows).
pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Room&_).
assert(Apart:YfYw ws item bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yl in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Loc b len Seg)as([Low|High] &_);lia. }
  exists ws,(YD bs),(fun _ _=>False);split.
- exact(Yex s bs tx msg fence first _ _ Group(fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _(conj Rows _))))).
+refine(YQl s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold YU in*;lia.
+intros b len Bad;contradiction.
+intros q Bad;contradiction.
Qed.
End Qra.
Module QcXi.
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
Import QaC QbO Qas QIE Qdl QaQ Qau QcA QHq.
Open Scope N_scope.
  Lemma Yiar {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns extra pl0 rows0 n0 bo0 arr0 buf0:YcK bs pl0 rows0 n0 bo0 arr0 tx log buf0 extra s -> (forall b len,extra b len ->w2n b+len<=w2n msg) ->YaW s bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YN6 s msg fence first ->Y7 s bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len).
Proof.
intros((hp0&o&f&H0&_&_&_&_&_&_&B0&T0&_&Old&_) &Ext&Apart)End(hp&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W&Group&ND&Bounds)Sub(h&wm&_&_&_&_&_&_&B&G&_&Floor).
assert(Eq:warm=wm).
{ refine(Yvu s hp h msg _ warm wm W B _ _).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(proj1 G r I)). }
subst wm.
  assert(EO:old=o).
{ refine(Yvu s hp hp0 bs _ old o Bl B0 _ _).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(proj1(proj1 Old r(in_or_app _ _ _(or_introl I)))). }
assert(EF:fresh=f).
{ refine(Yvu s hp hp0 tx _ fresh f Tx T0 _ _).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(proj1(proj1 Old r(in_or_app _ _ _(or_intror I)))). }
subst o f.
apply YAr.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(Ready&Away).
split;[exact Ready|].
intros b len c k[R|X]Seg;[exact(Away b len c k(Sub b len R)Seg)|].
apply in_app_or in I as[L|R];[exact(Apart hp0 old fresh H0 B0 T0 Old r L b len c k X Seg)|].
specialize(Floor r R);specialize(End b len X).
pose proof(proj1(Ydo s hp r c k Ready Seg));left;lia.
- intros b len[I|X];[exact(Bounds b len(Sub b len I))|exact(Ext hp H b len X)].
Qed.
End QcXi.
Module QTS.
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
Import QaC QhX QcD Qhc Qbnm Qcx Qas QawU Qkp Qag QIm Q8c Qan Qbo QaE Q2a QaM QQ Qd2 QIE QJz QoN Qoy Qaf QJ QJb Qra QcXi Qdl Qa5 QN Qat Qau QG QRK Qay Qae QHq Qct.
Open Scope N_scope.
Local Definition warm_cut:=before_mark YnP Yen.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qd2.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma Yias:List.forallb(Qag.entry_ok(strlit "ws")warm_member)(functions guestAst)=true/\ keeps_key(strlit "ws")warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Lemma Yiat {F}(e site:state 64 F):code e=Yi ->caller_path YnP YcQ site Yen e ->FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(YfM _ _ _ _ _ Path)as(t&Run&E).
rewrite<-(f_equal snd E:globals t=globals site).
exact(Yap _ _(proj1 Yias)(warm_cut,e)C(proj2 Yias)_ t Run).
Qed.
Definition admission_cache {F}(e:state 64 F)bs pl rows n bo arr tx log buf:=exists world item,w2n YG<=w2n world/\Yb0 e tx world item/\ Ych e world bs/\ (forall c k,YV item c k -> (w2n c+k<=w2n bs \/w2n(YD bs)+64<=w2n c) /\YU log YP c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) /\ YcK bs pl rows n bo arr tx log buf(Yoo world item)e.
Lemma Yiau {F}(start site e:state 64 F)lower bs pl rows n bo arr tx log buf msg fence first owns pl0 rows0 n0 bo0 arr0 buf0:mapped start ->Y03 start site e lower ->w2n YG<=w2n bs ->YaW site bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YN6 site msg fence first ->admission_cache e bs pl0 rows0 n0 bo0 arr0 tx log buf0 ->Yn0 site bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M(pre&mid&Root&Fresh&ToE&Path&Time&Heap&Fr&Keep)Base Tables Sub Warm(world&item&Low&Cache&Place&Gap&Layout).
assert(R:reached QG.entry_call start(Ydn false)mid).
{ rewrite Yh83 in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
pose proof(YJ _ _(YJ _ _(proj1 M)_ _ R)_ _(cut_path_reaches _ _ _ _ _ ToE))as Code.
assert(First:first_before Ye0 YnP(Ydn false)=Some Yen)by(vm_compute;reflexivity).
destruct(Yw0 Ye0 YnP _ _ _ _ _ Path First)as(other&Head&Tail).
pose proof(Y07 _ _ _ _ _ _ Head ToE)as ->.
destruct Fr as((h&t&H&T&Growth) &_&Dom&Byte&Globals).
pose proof Tables as(top&_&_&_&Ptr&Al&Cap&_&TF&FM&_&_&_&Ts&_).
unfold Yn in T;rewrite Ptr in T;injection T as<-.
pose proof(Globals(strlit "ts")(or_introl eq_refl))as Gt.
specialize(Heap tx ltac:(now rewrite<-Gt)h H).
assert(Before:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
pose proof(YlI e tx world item Before Cache)as Fit.
specialize Keep with(h:=h).
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a).
{ intros a L U;exact(Keep a H ltac:(lia)U). }
exists world,item;split;[|split;[|split;[|split]]].
- intros c k S;pose proof(Fit c k(or_intror S))as(_&_&B).
split;[exact(proj1(Gap c k S))|split;right;lia].
- apply(placed_cache_frame e site tx world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- exists top;refine(conj Ptr(conj Al(conj Cap(conj Before _)))).
refine(YiZ e site tx top world item Cache ltac:(lia) (Yiat e site Code Tail)Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_&_&B).
apply(Keep a H);unfold YC in Cell;[|lia].
destruct Seg as[(-> &_)|S];[lia|].
destruct Cache as(_&_&_&Room&Ready).
pose proof(Yt3 _ _ _ Ready _ _ S);lia.
- intros c k S;exact(proj1(proj2(Gap c k S))).
- refine(Yiar site bs pl rows n bo arr tx log buf msg fence first owns(Yoo world item)pl0 rows0 n0 bo0 arr0 buf0 _ _ Tables Sub Warm).
+refine(Y18 e site bs pl0 rows0 n0 bo0 arr0 tx log buf0 _ h top Layout _ H Ptr(proj1 Growth)Dom Byte Old).
exact(Yd3P e site bs pl0 rows0 n0 bo0 arr0 tx log _ h top(proj1 Layout)H Ptr Al Growth(Globals _(or_intror(or_introl eq_refl)))Gt Dom Byte Old).
+intros b len S;pose proof(Fit b len S)as(_&_&B);lia.
Qed.
End QTS.
Module QcXj.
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
Import QcD Qhc QZ Qan QaE QIE QbG QTS Qat Qau Qay Qae Qct.
Open Scope N_scope.
  Lemma reserve_high_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item regions:w2n YG<=w2n world ->Yb0 s tx world item ->Ych s world bs -> (forall c k,YV item c k -> (w2n c+k<=w2n bs \/w2n(YD bs)+64<=w2n c) /\YU log YP c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->YcK bs pl rows n bo arr tx log buf regions s -> (forall c k,YV item c k ->w2n(YD bs)+64<=w2n c ->regions c k) ->admission_cache s bs pl rows n bo arr tx log buf.
Proof.
intros Low Cache Placed Gap(Active&_&Apart)High.
exists world,item;refine(conj Low(conj Cache(conj Placed(conj Gap(conj Active _))))).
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
- destruct(proj1(Gap _ _ Seg))as[Early|Late];[now left|right;exact(High _ _ Seg Late)]. }
destruct Below as[Early|Late];[|exact(Apart h old fresh H Bl Tx Group r I b len c k Late Sg)].
destruct(proj1 Group r I)as(_&Away).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c k).
{ apply Away;[left;unfold YbC;right;right;right;right;right;auto|exact Sg]. }
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
Qed.
End QcXj.
Module QcXk.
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
Import QcD Qhc QZ Qan QaE QIE QbG QTS Qat Qau Qay Qae Qct QcXj QoA QoN.
Open Scope N_scope.
  Definition Yiav(bs world:word 64)item(base:word 64->N->Prop)b len:=base b len \/ (b=world/\len=w2n bs-w2n world) \/ (YV item b len/\w2n(YD bs)+64<=w2n b).
Lemma Yiaw {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item base:Yb0 s tx world item ->Ych s world bs ->YcK bs pl rows n bo arr tx log buf(Yoo world item)s ->YcK bs pl rows n bo arr tx log buf base s ->YcK bs pl rows n bo arr tx log buf(Yiav bs world item base)s.
Proof.
intros(_& (_&Slot) &_&Room&_) (_&_&_&tab&_&_&_&_&Eq&Bound&_) (_&Ext&Apart) (Active&Size&Sep).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
split;[exact Active|split].
- intros h H b len[B|[(-> & ->)|(Seg&_)]];[exact(Size h H b len B)| |exact(Ext h H b len(or_intror Seg))].
destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min&_).
destruct Active as(top&_&_&Ptr&_&_&Start&End&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-;lia.
- intros h old fresh H Bl Tx Group r I b len c k[B|[(-> & ->)|(Seg&_)]]Sg.
+exact(Sep h old fresh H Bl Tx Group r I b len c k B Sg).
+destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min&_).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c k).
{ apply(proj2(proj1 Group r I));[left;unfold YbC;right;right;right;right;right;auto|exact Sg]. }
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
+exact(Apart h old fresh H Bl Tx Group r I b len c k(or_intror Seg)Sg).
Qed.
Lemma admission_region_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf world item base:w2n YG<=w2n world ->w2n bs<=w2n log ->Yb0 s tx world item ->Ych s world bs -> (forall c k,YV item c k -> (w2n c+k<=w2n bs \/w2n(YD bs)+64<=w2n c) /\YU log YP c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->YcK bs pl rows n bo arr tx log buf(Yiav bs world item base)t -> (forall b len a,Yiav bs world item base b len ->YC b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a) ->admission_cache t bs pl rows n bo arr tx log buf.
Proof.
intros Low Log Cache Placed Gap Name Dom Byte Layout Keep.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a L U;apply(Keep world(w2n bs-w2n world)a);[right;left;auto|unfold YC;lia|lia]. }
refine(reserve_high_cache t bs pl rows n bo arr tx log buf world item _ Low _ _ Gap Layout _).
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
End QcXk.
Module QcXl.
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
Import QcD Qbnm Qcb Qe3 QT Qag QU Q8c Qan Qd1 QQ QcY Qd2 QIE Q9J Q8l QVb QJC Qai QoN Qaf QJ QbX Qaj QTS QcXk QY QN QG Qay.
Open Scope N_scope.
Definition located_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf:= (forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya6 start world) /\ admission_cache s bs pl rows n bo arr tx log buf.
Lemma located_cache_data {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf c dir floor:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros M Data Dom Byte Scan(Work&world&item&Low&Cache&Place&Gap&Lc).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
split;[now rewrite Gl|].
exists world,item;refine(conj Low(conj _(conj _(conj Gap _)))).
- refine(YiZ s t tx tx world item Cache(N.le_refl _)_ Dom Byte _).
+now rewrite Gl.
+intros;now rewrite Mem.
- apply(placed_cache_frame s t tx world bs item Cache Place);intros;now rewrite Mem.
- exact(proj1(ordinary_lookup_data s t bs pl rows n bo arr tx log buf _ c dir floor M Data Dom Byte Lc Scan)).
Qed.
Local Definition read_cut:=Yh guestFn_get_account.
Local Definition read_calls:=Eval vm_compute in fwd_iter 22(Qd2.callees read_cut).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Lemma Yiax:List.forallb(Qag.entry_ok(strlit "ws")read_member)(functions guestAst)=true/\ keeps_key(strlit "ws")read_member read_cut=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem account_located_cache input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key nib value(base:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out read_cut s ->FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n log ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+52<=w2n tx -> (forall b len,base b len ->w2n bs<=w2n b) ->query_owned base key ->Ya s(strlit "addr")key ->YcK bs pl rows n bo arr tx log buf base s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(read_cut,s)=(Some(panSem.Return value),t) ->lower<=clock t ->located_cache start s bs pl rows n bo arr tx log buf ->located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Out Here Nib NB SB Floor Log Cell Buf Code High Q Name Layout Scan Run Time(Work&world&item&Low&Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_&_&w&K&Bound).
pose proof Nib as AtNib.
rewrite(Ykt input ctxt s0 k out s _ D Out Here)in Nib.
change(FLOOKUP(globals(YcJ start))YaG=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as<-.
set(regions:=Yiav bs world item base).
assert(Cover:forall b len,regions b len ->w2n w+64<=w2n b/\w2n YG<=w2n b).
{ pose proof Cache as(_&_&_&Room&Ready).
intros b len[B|[(-> &_)|(Seg&_)]];[specialize(High b len B);lia|lia|].
pose proof(Yt3 _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)]. }
pose proof(reached_trans _ _ _ _ _ _ Out Here)as At.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as Cs.
pose proof(Yap _ _(proj1 Yiax)(read_cut,s)Cs(proj2 Yiax)_ t Run)as Gl.
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor regions w key value D At AtNib NB SB ltac:(lia)ltac:(lia)Cover Cell Buf Code U P(Yiaw s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)Scan Query Name Run Time)as(Lt&_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
exact(admission_region_cache s t bs pl rows n bo arr tx log buf world item base Low Log Cache Place Gap Gl Dom Byte Lt(fun b len a R W _=>Keep b len a R W)).
Qed.
End QcXl.
Module Q3A.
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
Import QcHs Qkp Qaw QIm QlD QcFC Qah QaJ QaM QQ Q7u QcFD Q0I Qai Qoy QJ QY QN QG Qae Qak Qba Qco QcXe QcXl QcD QoA Qct QoN QbX QaE Qcq Qas Qay QZ QIE Qat Qau Qbj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y7a start pre m e first lower bs pl rows n bo arr ws cells -> (forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->exists world item,Ya6 start world/\ Yb0 m tx world item/\Ych m world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\ YcK bs pl rows n bo arr tx log buf(Yoo world item)m) ->caller_path(Yfv "price")Yf4 p(Ydn false)m ->caller_path Ye0 Yen e Yf4 p ->lower<=clock p ->Yaw p ->forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->located_cache start p bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Index Source Head Tail Time Live tx' log' buf' J' B' Group'.
destruct(Source tx' log' buf' J' B' Group')as(world&item&Work&Cache&Place&GapC&Layout).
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
{ intros w Hw;unfold Yn in HpD,Hw;rewrite HpD in Hw;injection Hw as<-;exact Dig. }
destruct(YiaW input ctxt s0 k pre m p lower world D U P Root Fresh Time Head Sponge Digits)as(Gl&Keep).
specialize(Keep alloc key ToAlloc Hp).
pose proof G as(h0&_&_&H0&_&_&_&TxKey&_).
unfold Yn in H0;rewrite Hp in H0;injection H0 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(YbJ _ _ _ _ A)as Dom.
pose proof(reached_byte_order _ _ _ _ A)as Byte.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx' -> (w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory p a=memory m a).
{ intros a L U0 Away;rewrite Keep by lia;exact(Words h a H Away ltac:(lia)). }
pose proof Cache as(Bind& (_&Slot) &_&Room&Ready).
pose proof Place as(loCache&hiCache&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- intros w W;rewrite Gl,Bind in W;injection W as<-;exact Work.
- exists world,item;split;[exact Sponge|split;[|split;[|split]]].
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
End Q3A.
Module QvE.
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
Import lemmas.
Import alignment.
Import QcD Qhc Qbnm Qbl Qag Q8c Qan QI4 QcP QaE QQ Qd2 Qbh Qai Qaf Qc4 QJ QbX QN Qat Qau QG Qay Qee QjO Qae Qa0 QcA Qad Qct.
Open Scope N_scope.
Local Definition fresh_calls:=Eval vm_compute in fwd_iter 12(Qd2.callees Qc4.fresh_tx_call).
Local Definition fresh_member f:=List.existsb(fun g=>bool_decide(f=g))fresh_calls.
Lemma Yiay:List.forallb(Qag.entry_ok(strlit "ws")fresh_member)(functions guestAst)=true/\ keeps_key(strlit "ws")fresh_member Qc4.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Definition prior_cache(start pre:state 64 HostMemory.HostMemory) (bs bo arr log:word 64) :=exists hp world item old,Yn pre hp/\Ya6 start world/\ Yb0 pre hp world item/\Ych pre world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\ List.Forall2(YaV pre bs)(block_rows++[YaJ])old/\ Yd6 pre hp(Yoo world item)old.
Import QIE Qas Qcq.
Lemma prior_cache_allocate(start pre m:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Qc4.fresh_tx_call pre ->lower<=clock pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->prior_cache start pre bs bo arr log ->Ya3 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->exists world item,Ya6 start world/\ Yb0 m tx world item/\Ych m world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\ YcK bs pl rows n bo arr tx log buf(Yoo world item)m.
Proof.
intros M Base U P At Time Fresh Seed Active.
destruct Seed as(hp&world&item&old&H&Work&Cache&Place&Gap&Bl&Group).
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
exists world,item;split;[exact Work|split;[|split;[|split;[exact Gap|]]]].
- refine(YiZ pre m hp hp world item Cache(N.le_refl _)Gl Dom Byte _).
intros b len x S W;destruct(Fit _ _ S)as(L&_&Top);unfold YC in W;apply Words;lia.
- apply(placed_cache_frame pre m hp world bs item Cache Place);intros;apply Words;unfold sourceBase in Min;lia.
- split;[exact Active|split].
+intros h Hh b len R;destruct(Fit _ _ R)as(L&Size&Top).
unfold Yn in Hh;rewrite Q in Hh;injection Hh as<-;lia.
+intros h os fs Hh O F0 Gr.
assert(B0:88<=w2n bs).
{ destruct Active as(top&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))). }
pose proof(Ycxy pre m bs hp old B0 Bt Dom Words Bl)as Bm.
pose proof(Fit world 40(or_introl(conj eq_refl eq_refl)))as(_&_&Wtop).
destruct(Yclk m hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
pose proof(Ycxs pre m hp stop _ old fresh Group(fun b len R=>proj2(proj2(Fit b len R)))ltac:(lia)ltac:(lia)Dom Byte Words Layout)as All.
assert(Eo:os=old).
{ refine(Yvu m h stop bs _ os old O Bm _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_introl I)))). }
assert(Ef:fs=fresh).
{ refine(Yvu m h stop hp _ fs fresh F0 Slots _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_intror I)))). }
subst os fs;intros r I b len x k0 R;exact(proj2(proj1 All r I)b len x k0(or_introl R)).
Qed.
End QvE.
Module QeJ.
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
Import QcHs QcD Qhc QZ Qpv Qaw Qan Qah QQ QvC Qun Qai QbG QbX QvE QN Qat Qau QG Qae Qct QpL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition YdS(start pre:state 64 HostMemory.HostMemory) (bs arr:word 64):=exists hp world item,Yn pre hp/\Ya6 start world/\ Yb0 pre hp world item/\Ych pre world bs/\ forall b len,YV item b len ->w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b/\ YuN pre bs(fun old=>forall r,List.In r old ->forall c k,YV r c k ->YU b len c k)).
Definition Yiaz(start e:state 64 HostMemory.HostMemory)lower:=forall pre m first bs pl rows n bo arr ws cells,Y7a start pre m e first lower bs pl rows n bo arr ws cells ->YdS start pre bs arr.
Import QT Qcb Qcc Q1h QJ.
  Lemma catalog_entry_prior input ctxt s0 k init p pre bs bo arr pl rows n cell log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas init ->reached Yas init p pre ->YbT pre bo arr pl rows n bs cell ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YdS start pre bs arr ->prior_cache start pre bs bo arr log.
Proof.
intros D start Init To Cat J(hp&world&item&H&Work&Cache&Place&Gap).
destruct Cat as((B&_) & (idx&Journal) &Indexed&top&directory&parts&records&zones&keybuf&floor&_&_&_&_&_&Code&_).
destruct Journal as(_&key&log0&_&_&_&K&J0&_&_&Before&End&After&_).
rewrite J in J0;injection J0 as<-.
destruct Indexed as(hp0&log0&buf&old&r0&H0&J0&_&_&_&_&Bl&Group&_).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
pose proof(Ywd input ctxt s0 k init _ pre bs key D Init To B K)as Order.
exists hp,world,item,old;refine(conj H(conj Work(conj Cache(conj Place(conj _(conj Bl _)))))).
- intros b len Seg;destruct(Gap b len Seg)as[Low|[High _]];unfold YU;lia.
- split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Away);split;[exact Ready|].
intros b len c size Region Sg.
pose proof Work as(Low&_).
pose proof(YlI pre hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache b len Region)as(L&_).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c size).
{ apply Away;[unfold YEo,YbC;right;right;right;right;right;auto|exact Sg]. }
unfold YU in Prefix|-*;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Region as[(-> & ->)|Seg].
+destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->;lia.
+destruct(Gap b len Seg)as[Early|[_ Late]];[lia|exact(Late hp old Bl(fun q InQ=>proj1(proj1 Group q InQ))r I c size Sg)].
Qed.
Theorem Yib0 input ctxt s0 k sys lower bs bo arr pl rows n cell log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YbT sys bo arr pl rows n bs cell ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->YdS start sys bs arr ->prior_cache start sys bs bo arr log.
Proof.
intros D start U P At Time Cat J Cache.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YS7 _ _ start sys lower system_after_record M(Yac _ _ _ D)U P At Time)as(other&init&Bo&Init&Ptr0&To).
exact(catalog_entry_prior input ctxt s0 k init _ sys bs bo arr pl rows n cell log D Init To Cat J Cache).
Qed.
End QeJ.
Module Qsg.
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
Import extra.
Import HostMemory.
Import QhU QcD Qbmp QbmM Qag FrameIterationWork Qa4 Qcm Qbq QaR QQ Qac QpH QN Qat Qau.
Import QcWw QeJ Qct Qcy Qgm.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yl7(bs arr tx packet:word 64)item:=forall b len,YV item b len ->w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b/\w2n b+len<=w2n tx) \/w2n packet+96<=w2n b.
Lemma Yib1(s:S)h hp ws w item next:Yb0 s h ws item ->Yb0 s hp w next ->next=item.
Proof.
intros(Key& (_&At) &_&_&B' &W' &S' &T') (K& (_&Slot) &_&_&B&W&St&T).
rewrite K in Key;injection Key as<-.
rewrite Slot in At;injection At as Same.
pose proof(Yrq s h item(conj B'(conj W'(conj S'(YKU _ _ _ _ _ _ T')))))as X.
pose proof(Yrq s hp next(conj B(conj W(conj St(YKU _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;rewrite X in Y;exact(eq_sym Y).
Qed.
Lemma Yib2(bs arr tx packet hp:word 64)item next:88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->w2n packet+96<=w2n hp ->Yo5 hp item next ->Yl7 bs arr tx packet item ->Yl7 bs arr tx packet next.
Proof.
intros L A B C D Step Old c k Seg.
assert(Block:YU bs(w2n arr+128-w2n bs)c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold YU;lia. }
assert(Tx:YU tx(w2n packet+96-w2n tx)c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold YU;lia. }
unfold YU in*;lia.
Qed.
Theorem Yib3(start sys head:S)lower bs arr tx packet:mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YdS start sys bs arr -> (exists w q,Yaz sys w q/\Yb0 head tx w q) -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->exists ws item,Yaz x ws item) ->YiYo head lower packet ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->forall ws item,Yaz x ws item ->Yl7 bs arr tx packet item.
Proof.
intros M L A B C(h&world&old&_&_&Witness&_&Layout) (w0&q& (top&_&_&_&Base&First) &Second)Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next(hp&_&_&_&_&New).
rewrite(Yib1 head tx hp w0 w q next Second New).
pose proof(Yib1 sys h top world w0 old q Witness First)as E;subst q.
intros c k Seg;destruct(Layout c k Seg)as[Low|[High _]];[now left|right;left].
exact(conj High(proj2(proj2(YlI head tx w0 old Base Second c k(or_intror Seg))))).
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws&item&Cache).
intros w next New.
pose proof Cache as(hp&Ptr&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(path_mapped _ _ _ _ M(Ycl head a P))as Ma.
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YR,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct(classic(Y9T a b ws(Yq item)))as[Change|Same].
+destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit&Carry).
exact(Yib2 bs arr tx packet hp item next L A B C Fit Carry(IH ws item Cache)).
+pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End Qsg.
Module QcXm.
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
Import extra.
Import HostMemory.
Import QhU QcD Qbmp QbmM Qag FrameIterationWork Qa4 Qcm Qbq QaR QQ Qac QpH QN Qau.
Import QcWw Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qsg.
  Theorem Yib4(head:S)lower tx packet old:mapped head ->w2n tx<=w2n packet -> (exists ws,Yb0 head tx ws old) -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->exists ws item,Yaz x ws item) ->YiYo head lower packet ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->forall ws item,Yaz x ws item ->Yo5 tx old item.
Proof.
intros M C(w0&First)Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next(hp&_&_&_&_&New).
rewrite(Yib1 head tx hp w0 w old next First New).
intros p k _ _ _ Clear;exact Clear.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws&item&Cache).
intros w next New.
pose proof Cache as(hp&Ptr&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(path_mapped _ _ _ _ M(Ycl head a P))as Ma.
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YR,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct(classic(Y9T a b ws(Yq item)))as[Change|Same].
+destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit&Carry).
intros p k L W Bound Clear.
exact(Carry p k L W ltac:(lia)(IH ws item Cache p k L W Bound Clear)).
+pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End QcXm.
Module QYg.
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
Import QdB QcD Qel Qln Qcy QlH Qfh QkO QN Qat Qau Qae QcA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnq.
Definition Yib5(s:S)ceiling(owns:word 64->N->Prop)b len:=owns b len/\w2n b+len<=ceiling/\ forall ws item,Yaz s ws item ->forall c k,YV item c k ->YU b len c k.
Lemma Yib6 s ceiling owns:Yf5(Yib5 s ceiling owns)s.
Proof. intros ws item L b len(_&_&Clear);exact(Clear ws item L). Qed.
  Theorem Yib7 s dir lo ceiling owns:Yfw dir lo ceiling owns s ->YLF s dir ->Yfw dir lo ceiling(Yib5 s ceiling owns)s.
Proof.
intros(h&ps&rs&zs&ix&Ptr& (m&Old&Limit&Id&Live) &Span) (hp&parts&records&zones&index&Dir&Name&Ready&Clear).
pose proof(proj1 Dir)as H.
assert(U:forall u,Yn s u ->u=hp)by(intros u Hu;unfold Yn in Hu,H;rewrite H in Hu;now injection Hu).
pose proof(U h Ptr)as ->;pose proof(U m(proj1 Old))as ->;assert(ix=index).
{ refine(Ya9 s hp hp ix index(YaQ _ _ _ Live) (YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v/\records v).
pose proof(YhZp s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,YeK s hp dir ps common zs b len ->YeK s hp dir ps rs zs b len/\YeK s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] &N)|(v&k& [L _] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto.
- apply(YwP s s hp hp dir parts ps records zones Dir(fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto. }
assert(Seen:YrD s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
exists hp,ps,common,zs,index;refine(conj H(conj Seen _)).
intros b len Q.
assert(Prev:YeK s hp dir ps rs zs b len \/YV index b len).
{ destruct Q as[D|D];[left;exact(proj1(Back b len D))|now right]. }
destruct(Span b len Prev)as(Own&Lo&End).
split;[|auto];split;[exact Own|split;[exact End|]].
intros ws item L;apply(Clear ws item L b len).
destruct Q as[D|D];[left;exact(proj2(Back b len D))|now right].
Qed.
End QYg.
Module QcXn.
Import Qnq.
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
Import QdB QcD Qb2 Qel Qln QlH Qfh QkO QN Qat Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYg Qfg Qo0 QQ.
  Lemma Yib8(s t:S)dir hp top parts records zones index ws item:YLF s dir ->Yaz s ws item ->Yaz t ws item ->YcW s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->YaD s hp index ->mapped s ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,YeK s hp dir parts records zones b len \/YV index b len ->forall a,YC b len a ->memory t a=memory s a) ->YLF t dir.
Proof.
intros Seed Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep.
pose proof(proj1 Dir)as H.
pose proof(YeDR _ _ _ _ _ _ _ Dir(N.le_refl _))as Limit.
assert(Fz:YrD s dir(w2n hp)parts records zones index).
{ exists hp;auto. }
assert(Any:Yfw dir 0(w2n hp) (fun _ _=>True)s).
{ exists hp,parts,records,zones,index;refine(conj H(conj Fz _)).
intros b len P;split;[exact Logic.I|split;[lia|]].
destruct P as[D|D];[exact(proj1 Limit b len D)|exact(proj2 Limit index Name Ready b len D)]. }
pose proof(Yib7 s dir _ _ _ Any Seed)as Sel.
destruct(covered_step dir _ _ _ s t hp top parts records zones index Sel Fz M H Ptr Grow Dom Byte A I Keep)as(h&ps&rs&zs&ix&P& (m&D&L&N&R) &Span).
pose proof(proj1 D)as Q;unfold Yn in P,Q;rewrite P in Q;injection Q as<-.
exists h,ps,rs,zs,ix;refine(conj D(conj N(conj R _))).
intros w q Live b len Piece.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(Yib6 s(w2n hp) (fun _ _=>True)ws item Before b len(proj1(Span b len Piece))).
Qed.
End QcXn.
Module Q73.
Import QqU Qab Qnq.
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
Import QdB QcD Qb2 Qel Qln QlH QN Qat Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYg QQ.
Import QcXn QJE.
Lemma Yib9(s t:S)dir hp top parts records zones index ws item:YlB s dir ->Yaz s ws item ->Yaz t ws item ->YcW s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq index)) ->YaD s hp index ->mapped s ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,YeK s hp dir parts records zones b len \/YV index b len ->forall a,YC b len a ->memory t a=memory s a) ->YlB t dir.
Proof.
intros(Layout&Zones)Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep;split.
- exact(Yib8 s t dir hp top parts records zones index ws item Layout Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep).
- exact(YhbA s t dir hp top parts records zones ws item Zones Before After Dir M Dom Byte Ptr Grow A(fun p len J=>Keep p len(or_introl J))).
Qed.
End Q73.
Module QBv.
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
Import QcD Qb2 QeD QlT Qag Qel FrameIterationWork Qa4 Qcm QaR QQ Qb6 Qac QqU Q73 Qfh Qms QlL QkO QnI Qu4 QG4 Qha Qat Qau QEz Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YibA(s:S)dir area tx:YdG s dir(Yc2 area tx) ->YSQ s dir tx(dimword 64).
Proof.
intros(h&ps&rs&zs&D&_&_&Lists).
exists h,ps,rs,(YHR zs(fun _ _=>Yc2 area tx)).
split;[exact(Yhbk s h dir ps rs zs _ D Lists)|].
intros ad j b n Known[_(p&len& (Bound&_) &Lo&Hi)].
left;lia.
Qed.
Theorem YibB(Live:S->Prop)head dir(tx:word 64)high lo owns:mapped head ->Yfw dir lo(w2n tx)owns head ->YSQ head dir tx(dimword 64) ->YiZ7 Live head dir(w2n tx)high lo owns ->forall x,live_history Live head x ->Yan Yar x=true ->high+1<clock x ->YSQ x dir tx(dimword 64).
Proof.
intros M Cover Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- destruct Seed as(h&ps&rs&zs&Dir&Gap).
exists h,ps,rs,zs;split;[exact(YuU head(Yc9 head)h dir ps rs zs eq_refl Dir)|exact Gap].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
pose proof(YCt Live head dir(w2n tx)high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia)La(Lb Again)Reads)as(hp&parts&records&zones&index&H&Cap& (h&Dir&_) &Keep).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M(Ycl head a Prefix))as Ma.
destruct(YiZ6 a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yhb4 a b dir tx(dimword 64)hp top parts records zones(IH On ltac:(lia))Dir Ma D B Pt Grow _(fun p len J=>Keep p len(or_introl J))).
refine(Yap(strlit "bal_accounts")YhP _(YR,dec_clock a)(proj1 Ma)_ _ _ Run);vm_compute;reflexivity.
Qed.
Definition Yok(s:S)dir(tx:word 64) :=YzR s dir(w2n tx) /\YSQ s dir tx(dimword 64).
Lemma YibC(s t:S)dir hp top parts records zones index ws item(tx:word 64):YSQ s dir tx(dimword 64) ->YrD s dir(w2n tx)parts records zones index ->YlB s dir ->Yaz s ws item ->Yaz t ws item ->mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,YeK s hp dir parts records zones b len \/YV index b len ->forall a,YC b len a ->memory t a=memory s a) ->YlB t dir/\Yok t dir tx.
Proof.
intros Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep.
pose proof Frozen as(h&Dir&_&Name&Ready).
pose proof(proj1 Dir)as Ph;unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
split;[exact(Yib9 s t dir hp top parts records zones index ws item Layout Old New Dir Name Ready M Pt Grow Dom Byte A I Keep)|].
split.
- exact(YhZs t dir(w2n tx)parts records zones index(YOw s t dir(w2n tx)parts records zones index hp top Frozen M H Pt Grow Dom Byte A I Keep)).
- exact(Yhb4 s t dir tx(dimword 64)hp top parts records zones Gap Dir M Dom Byte Pt Grow A(fun p len J=>Keep p len(or_introl J))).
Qed.
End QBv.
Module QWV.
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
Import QdB QeN Qo0 Qel QBR QOo QcSR QG4 QsH Qb82 QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YibD(s:state 64 HostMemory.HostMemory)hp dir parts records zones(fence:word 64):YcW s hp dir parts records zones ->Y7p s hp dir parts records zones(w2n fence) ->YSQ s dir fence(dimword 64) ->let rs:=Yt6 s hp dir in let zs:=Yhb1 zones fence(dimword 64)in YcW s hp dir parts rs zs/\ Y7p s hp dir parts rs zs(w2n fence) /\ (forall ad k p len,rs ad ->zs ad k p len ->w2n p+len<=w2n fence) /\ forall c k,YcL parts records zones c k ->YcL parts rs zs c k.
Proof.
intros D(Read&Ix)Gap rs zs.
pose proof(Yhb5 s dir fence(dimword 64)Gap hp(proj1 D))as Buff.
assert(Low:forall c k,YeK s hp dir parts rs zones c k ->w2n c+k<=w2n fence).
{ intros c k J;exact(Read c k(YH0 _ _ _ _ _ _ _ _ _ _ D J)). }
destruct(YML _ _ _ _ _ _ D)as(H&Name&Base&Bounds&Index&Lists).
split.
- refine(conj H(conj Name(conj Base(conj Bounds(conj Index _))))).
destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
*intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Hd&Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|left;apply Low;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*Yuu k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
*intros ad A;destruct(Rc ad A)as(c&n&J&B);exists c,n;auto.
*intros ad k c n A((b&m&J&L&U) &_).
destruct(Cov ad k b m A J)as(q&r&Old&Q&R);exists q,r;split;[exact Old|lia].
*intros ad peer k c n A B((b&m&J&L&U) &_).
specialize(Sep ad peer k b m A B J);unfold YU in*;lia.
*intros ad peer k j A B Diff c n q r((b&m&J&L&U) &_) ((v&t&V&X&Y) &_).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold YU in*;lia.
*intros ad k c n A((b&m&J&L&U) &_);specialize(Fit ad k b m A J);lia.
- split;[exact(conj Low Ix)|split].
+intros ad k p len A(_&Clear);unfold YU in Clear;pose proof(w2n_lt p);lia.
+intros c n(Cover&Ad&Zone);split;[exact Cover|split].
*intros ad A;exact(Ad ad(A _ _ _ D)).
*intros ad k q r A((v&t&V&X&Y) &_).
specialize(Zone ad k v t(A _ _ _ D)V);unfold YU in*;lia.
Qed.
Theorem YibE(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:YiNh s bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n fence) ->YSQ s dir fence(dimword 64) ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&D&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (_&Reads) &IX)Gap.
destruct(YibD s hp dir parts records zones fence D Reads Gap)as(New&Limit&Small&Ret).
exists hp,parts,(Yt6 s hp dir),(Yhb1 zones fence(dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.
End QWV.
Module QcXo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QBv QG4 QWV Qfh Qkx Qc5X Qbph QnO QCz Qc5J QtF Qab QaQ QlT Qu4 Qas QaC Qat.
Import HostMemory.
Import QbU Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YibF(s t:S)dir tx:Yj t=Yj s ->Yok s dir tx ->Yok t dir tx.
Proof.
intros E(L&h&ps&rs&zs&D&Gap).
split;[exact(YwU s t dir _ E L)|].
exists h,ps,rs,zs;split;[exact(YuU s t h dir ps rs zs E D)|exact Gap].
Qed.
  Theorem YibG(s:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp sources:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in Ym6 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yok s dir tx ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Yde sources b len) -> (forall p k,Yde sources p k ->w2n fence<=w2n p) ->Yn s hp ->w2n msg+176<=w2n packet ->YbG s msg ->YjZ s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp-w2n fence) (Yde sources).
Proof.
intros owns bytes Packet(Reads&h&ps&rs&zs&D&End)Tables Above Ptr Room(A&K).
pose proof Tables as(_&_&_&_&_&_&_&_&Tx&Fm&_).
pose proof(YhZr s bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n tx) (w2n fence)Packet Reads ltac:(lia))as Together.
assert(Gap:YSQ s dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(End ad j b len R Z);pose proof(w2n_lt b);unfold YU in*;lia. }
split.
- exact(YhUJ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp(YhTs s bs tx msg fence first owns _ Tables) (or_intror(conj eq_refl eq_refl))ltac:(lia)Ptr(YibE s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap)A K).
- split;[exact Tables|split;[intros b k a J C;reflexivity|]].
refine(Yh2J s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)sources _ Above).
destruct Together as(top&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (_&Limit) &_).
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact Limit.
Qed.
End QcXo.
Module QBA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaC Qas QbU Qu3 Qkx QeG QnO QCz Qbpn QKn Qab QBv QcXo QaQ Qau QtF QKR Qae Qc5a QIN.
Open Scope N_scope.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YlJ(t before:S)bs pl rows n bo arr tx log buf msg fence first packet stop:=Y7 t bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\ memaddrs before=memaddrs t/\be before=be t/\ (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) /\ (forall k,List.In k YrX ->FLOOKUP(globals before)k=FLOOKUP(globals t)k).
Theorem YibH(tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 sources:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yg0 tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->YhG tailfin hp0 sources(Yde sources) ->Yn tailfin hp0 -> (forall r,List.In r sources ->Yau r=32 ->Yav(YHp(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))r) -> (forall r,List.In r sources ->Yau r=32 ->w2n packet+96<=w2n(Yq r)) ->96<=bytes ->w2n msg+176<=w2n packet ->Ym6 b bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yok before dir tx ->YbG b msg ->Yj b=Yj before -> (forall p k,Yde sources p k ->w2n packet+96<=w2n p/\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\ YjZ b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Yde sources).
Proof.
intros owns bytes(Tables&Db&Bb&Keep&Keys)Layout Rows H0 Sep Floor Len Msg Packet Limits Warm Frame.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:Yn before hp0)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/Yde sources p k).
pose proof(YhUN tailfin tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm sources hp0 _ owns Tables Layout eq_refl eq_refl eq_refl Sep Rows H0)as Et.
pose proof(Yh2Z tailfin before bs tx msg fence first ext packet bytes Et(or_introl Own)Len ltac:(lia)ltac:(lia)Msg Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.
assert(Above:forall p k,Yde sources p k ->w2n packet+96<=w2n p).
{ intros p k(r&I&W&J);pose proof(YnV tailfin hp0 r p k(proj1(Rows r I W))J);pose proof(Floor r I W);lia. }
split.
- intros p k J;split;[exact(Above p k J)|].
pose proof(proj2(proj2(YhUM tailfin hp0 sources _ Rows H0 p k J))hp0 H0);lia.
- assert(Ptr:Yn b hp0).
{ change(Yn(Yj b)hp0);rewrite Frame;exact Hb. }
refine(YibG b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources Packet(YibF before b dir tx Frame Limits) (YvF before b bs tx msg fence first ext Frame Eb)_ Ptr Msg Warm).
intros p k J;pose proof(Above p k J);lia.
Qed.
End QBA.
Module QCL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaa Qbpm QKn Qab QaQ Qat QlP QvH QtF Qxc.
Open Scope N_scope.
  Definition Yom {F}(t before:state 64 F)tx packet:=Ykb t before tx/\ FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx) /\ forall p len a,YU p len packet 96 ->YC p len a ->memory before a=memory t a.
Lemma Y6o {F}(t before:state 64 F)bs tx msg fence first owns packet bytes:Y7 t bs tx msg fence first owns ->owns packet bytes ->96<=bytes ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->memaddrs before=memaddrs t ->be before=be t -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) -> (forall k,List.In k YrX ->FLOOKUP(globals before)k=FLOOKUP(globals t)k) ->Yom t before tx packet.
Proof.
intros Tables Own Len Room Fit Dom Byte Keep Keys.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
split.
- exact(conj Dom(conj Byte(Yh2Y t before bs tx msg fence first owns packet bytes Tables Own Len ltac:(lia)ltac:(lia)Room Fit Keep))).
- split;[rewrite Keys by(cbn;tauto);exact Ts|].
intros p len a Gap(Lo&Hi);apply Keep;intros i I E;subst a.
rewrite Yo in Lo,Hi by lia;unfold YU in Gap;lia.
Qed.
Theorem YibI {F}(t before b:state 64 F)tx packet hp outer sources:Yom t before tx packet ->Yj b=Yj before ->Yh5 t tx hp outer sources ->YhG t hp sources(Yde sources) ->Yh5 b tx hp outer sources/\ ((forall p len,Yde sources p len ->YU p len packet 96) ->YhG b hp sources(Yde sources)).
Proof.
intros(Snap&Ts&Keep)Frame Directory Rows.
pose proof(YMf t before tx hp outer sources Directory Snap Ts)as AtBefore.
split.
- refine(YMf before b tx hp outer sources AtBefore(YEI before before b tx Frame(YTw before tx))_).
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));now rewrite Frame.
- intro Clear;refine(YUW before b hp sources _ Frame _).
refine(YgHa t before hp sources _ Rows(proj1 Snap)(proj1(proj2 Snap))_).
intros p len a J;exact(Keep p len a(Clear p len J)).
Qed.
Lemma YibJ {F}(b mid:state 64 F)tx hp outer sources(Y:word 64->N->Prop):Yh5 b tx hp outer sources ->YhG b hp sources(Yde sources) ->Ykb b mid tx ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) -> (forall p len,Yde sources p len ->Y p len) ->Ycd(Yde sources)b mid ->Yh5 mid tx hp outer sources/\YhG mid hp sources Y.
Proof.
intros Directory Rows Snap Ts Incl Keep.
exact(conj(YMf b mid tx hp outer sources Directory Snap Ts) (YgHb b mid hp sources _ Y Rows(proj1 Snap)(proj1(proj2 Snap))Incl Keep)).
Qed.
End QCL.
