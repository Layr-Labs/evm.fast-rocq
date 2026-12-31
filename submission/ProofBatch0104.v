From Candidate Require Import ProofBatch0098 ProofBatch0097 ProofBatch0100 ProofBatch0103 ProofBatch0099 ProofBatch0080 ProofBatch0054 ProofBatch0006 ProofBatch0000 ProofBatch0036 ProofBatch0064 ProofBatch0065 ProofBatch0066 ProofBatch0034 ProofBatch0002 ProofBatch0007 ProofBatch0001 ProofBatch0023 ProofBatch0045 ProofBatch0024 ProofBatch0039 ProofBatch0089 ProofBatch0012 ProofBatch0013 ProofBatch0062 ProofBatch0102 ProofBatch0090 ProofBatch0021 ProofBatch0067 ProofBatch0055 ProofBatch0014 ProofBatch0085 ProofBatch0096 ProofBatch0086 ProofBatch0082 ProofBatch0047 ProofBatch0011 ProofBatch0046 ProofBatch0040 ProofBatch0044 ProofBatch0003 ProofBatch0095 ProofBatch0093 ProofBatch0094 ProofBatch0077 ProofBatch0058 ProofBatch0078 ProofBatch0092 ProofBatch0101 ProofBatch0071 ProofBatch0026 ProofBatch0018 ProofBatch0081 ProofBatch0022 ProofBatch0004 ProofBatch0053 ProofBatch0075 ProofBatch0052 ProofBatch0028 ProofBatch0056 ProofBatch0051 ProofBatch0037 ProofBatch0032 ProofBatch0020 ProofBatch0061 ProofBatch0029 ProofBatch0063 ProofBatch0035 ProofBatch0057 ProofBatch0038 ProofBatch0025 ProofBatch0005 ProofBatch0041 ProofBatch0070 ProofBatch0079 ProofBatch0069 ProofBatch0072 ProofBatch0073 ProofBatch0059 ProofBatch0068 ProofBatch0074 ProofBatch0076 ProofBatch0060 ProofBatch0049 ProofBatch0010 ProofBatch0088 ProofBatch0009 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0084 ProofBatch0083.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module Qbnf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDI QgW QKB QA3 QbnB QbnD QFp QbnE QdU Qb3 QbmU QbnL Qat QZ QT QcP Qch QcK Qjd Qan Qaa Qao QaG Qah QbK QQ QbO Qac Qai QAl Qaf QJ Qb0 Qab QY QN Qdm QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Lemma creation_child_band ws sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->w2n YG<=w2n ws ->FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws) ->Yr1 pre entry ws bs ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->Ready final/\Yr1 pre final ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Front World Band Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(Ygx9 pre bs pl rows n bo arr tx log builder msg fence first ws entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YE p child)by(change(YE(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Ycf entry p _ _ _ _ _ _(Ya3 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yggl input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
assert(Initial:Yr1 pre p ws bs)by(intros q L H;rewrite(f_equal memory E:memory p=memory entry);exact(Band q L H)).
pose proof(transfer_switch_band ws sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Floor Top Work Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key))as KeepBand.
refine(paid_prologue_band pre bs pl rows n bo arr tx log builder msg fence first ws input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(paid_dispatch_band pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child ws D Visit Act Fr Low Front ltac:(rewrite G;exact World))).
- change(Yhu(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbI _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qch.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YftS input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:{ intros q L H;rewrite(KeepBand site s args b ls rt Reach Here Enter outcome t Call Good q L H);exact(Initial q L H). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qbnf.
Module Qbng.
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
Import alignment.
Import SourceSemantics Parameters.
Import QDI QgW QKB Qbkl Qbkm QA3 QbnS QbnP QFp QbnO QdU Qb3 QC8 QbnQ Qat QZ QT QcP Qch QcK Qjd Qan Qaa Qao QaG Qah QaE QbK QQ QbO Qac Qai QAl Qaf QJ Qab QY QN Qdm QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YgyE sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->Step final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YgxS origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YE p child)by(change(YE(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Ycf entry p _ _ _ _ _ _(Ya3 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yggl input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(YgxV origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key))as KeepLayout.
refine(proj2(YgxU pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first Before After input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(YgxX pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Layout Before After))).
- change(Yhu(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbI _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qch.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YftS input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qbng.
Module Qbnh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW QbfN QbfR QzQ QNu QAB Qb3 QZ Qhg QT QU QbZ Qao Qbj QQ Qac QJ Qab QY QnA QN Qba.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgyF(a stop t:S)ev rec ca sender bs tx msg fence first o r:mapped a ->Ygg2 t r stop o ->evaluate(nonce_tail false,a)=(o,stop) ->Yq1 o ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Ya a(strlit "sender_address")sender ->Ya a(strlit "contract_address")ca ->Yci a bs tx msg fence first ca ->exists sp fp m en fin child,Yl t=Yl fin/\ ((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child) /\ reached(nonce_tail false)a(Yh guestFn_start_child)en/\ Yq1 child/\evaluate(Yh guestFn_start_child,en)=(child,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\YiX en YfT/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals a|+ (strlit "scratch_ptr",ValWord m) /\ Yj en m 16=panSem.Word sender/\Yj en m 32=panSem.Word ca/\ Yj en m 152=Yj a ev 168/\Yj en m 160=Yj a ev 176/\ (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory en q=memory a q) /\ Yci en bs tx msg fence first ca/\ FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros Ma Return Run Flow Fr Gap Stack Sender Ca New.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Ygfj a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygg9 x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
pose proof(path_mapped _ _ _ _ Ma Next)as Msite.
destruct(YggB site last m sp fp ca o(proj1 Msite)Cm Ms Fs Cs Flow Tail)as(en&fin&child&Into&Frame&Msg&Kind&Mark0&Mem0&Start&Size&Contract&Scalar&Call&Back&Result).
exists sp,fp,m,en,fin,child.
destruct(Return fin child(eq_trans End(eq_trans Exit Back))Result)as(Final&Outcome).
refine(conj Final(conj Outcome(conj(reached_trans _ _ _ _ _ _ Next Into)(conj _ _)))).
{ destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]. }
refine(conj Call(conj Msg(conj Kind(conj Contract(conj Mark0(conj Mem0(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
unfold Yj;rewrite(f_equal memory Frame:memory en=memory site),(f_equal globals Frame:globals en=globals site).
refine(conj Gl(conj From(conj To(conj A(conj B(conj Outside(conj _(conj Sp Fp)))))))).
refine(Ycf site en bs tx msg fence first ca(Ya3 site en _ _ _ _ _ Frame)_).
refine(Ycf a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yjg a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Qbnh.
Module Qbni.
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
Import QFe Qjn QgW QUl Qblr Qbl2 QTd Qbf8 QE2 Qb3 QbmZ QbmU QFt QbNy Q1d Qat QT QU Qan Qvk QaF Qah Qvg QyM QaE QQ QbO Qa9 Qac Qai QJ QaW Qb0 Qab Qaj QY QN Qdm QG Qay Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem YgyG input ctxt initial k sys d(s t:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->Yr1 s t ws bs.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaP _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Ycc s z bs tx msg fence first/\Rows z/\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya3 s g bs tx msg fence first E)as Pass.
pose proof(Ycf s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(Y0W input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Root U P Tg Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(Ygty input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K(YcW s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs) (YcT s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(YgfV s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Rz&Cz).
pose proof(Ysn z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Ycc s u bs tx msg fence first)by(intros X H;exact(proj1(Yxq z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru&Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(YkZ input ctxt initial k d _ u D Sd(reached_trans _ _ _ _ _ _ Path At))as(base&BG&K).
pose proof(proj1 New)as(_&_&_&_&_&_&_&_&_&_&_&_&B&_).
rewrite B in BG;injection BG as<-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof Ru as(prior& (rn&_&_& (ptr&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof New as(R&Index&Ord1&All).
destruct(YgxJ u last bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ M At)R Index Ord1 All Order K Before After J Cap A(or_intror(Ycf s u _ _ _ _ _ _ Pass Key))Body)as(_&_&_&_&_&_&Early).
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ycf s g _ _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Key)as Kg.
destruct(YlT g bs tx msg fence first ca Kg(proj1(proj2 Tg)))as(Tk&Bk).
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
pose proof(YgvX input ctxt initial k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first ca val D M0 Sys(reached_trans _ _ _ _ _ _ Sub Visit)U P Base Span(proj1 Tg)Work Floor Tk Bk Arg Get ltac:(lia))as Band.
destruct Live as(p&_&_&_&Hp&_&_&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold Yn in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
intros a Low Top.
rewrite(f_equal memory End:memory t=memory last),Early by lia.
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite(Band a Low Top),(f_equal memory E:memory g=memory s);reflexivity.
Qed.
End Qbni.
Module Qbnj.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qez QaD QgW Qb3 QbfG QZ QT QU QQ Qab Qaj Qar Qdm Qau QaT Qae QbA Qa0 QcI Qaz.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yd5 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YgyH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybw st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YpX in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybo s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yq stored=Yq row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yq stored))in Stored;change(Yj s tx 56=Word(Yq row))in Cell;congruence).
rewrite Val in Slot.
destruct(YlX s mid 56 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yq row))by(change(Yj(Yl en)tx 56=Word(Yq row));rewrite Entry;exact Cell).
pose proof(Yeg s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(Yid s en hp row(f_equal(@memory 64 F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgTe en bs tx msg fence first addr created_row hp row(Ycf s en bs tx msg fence first addr(Ya3 s en _ _ _ _ _ Entry)Safe)Member eq_refl Ce Pe(proj1 RowE))as Query.
destruct(Ygfs en fin bs pl rows n bo arr tx log builder msg fence first hp created_row row addr(n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi Query Me T K V Body)as(Last&Frame).
intros a Low High.
change(memory(Yl mid)a=memory(Yl s)a).
rewrite Exit,<-Entry.
refine(Frame(n2w 88)(w2n bs+80-88)a _ _).
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qbnj.
Module Qbnk.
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
Import QFe Qjn Qbni QgW Qbl1 Qblq QxL Qbnj Qbls QbfY QbgR Qbfa QbmU QFt QbNy QC8 QbnH Qat QT Qan Qvk QaF Qah QyM QaE QQ Qa9 Qac Qai QJ Qb0 Qab QY QN Qdm QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgyI input ctxt initial k sys d(s z:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Tables s ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Rows s ->Cache s ->creation_trace s ca z ->Rows z/\Cache z/\Yr1 s z ws bs.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yl y=Yl x ->Rows x ->Cache x ->Rows y/\Cache y).
{ intros x y Eq R C;exact(conj(YcW x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R) (YcT x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra&Ca).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta&Ka).
destruct(YkZ input ctxt initial k d _ a D Sd Da)as(base&BG&K).
pose proof(proj1 Ta)as(_&_&_&_&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in BG;injection BG as<-.
destruct(YgsV bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb&Cb).
destruct(Ygg1 input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ygtx c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first v e ca E Tv(Ycf c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
destruct(Ygtz input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as(Rf&Cf).
destruct(Frame f z F Rf Cf)as(Rz&Cz).
refine(conj Rz(conj Cz _)).
pose proof Ra as(prior& (rn&_&_& (ptr&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof Ta as(R&Index&Ord&All).
destruct(YgxG a b bs pl rows n bo arr tx log builder msg fence first ret Ma R Index Ord All Order K Before After J Cap Done)as(_&_&_&_&_&Clear).
pose proof(YgyH c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as Marked.
pose proof(YgyG input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as Nonce.
intros q Low Top.
rewrite(f_equal memory F:memory z=memory f),(Nonce q Low Top),(f_equal memory E:memory e=memory v).
rewrite(Marked q ltac:(lia)Top),(f_equal memory B:memory c=memory b),(Clear q ltac:(lia)),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
End Qbnk.
Module Qbnl.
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
Import QFe QZY Qjn QDI QgW Qbnf Qbng QbfF QJO Qbfr Qbfh QJP Qbnh Qbfg QKf QbfY Qbnk Qblz Qbkl Qbkm QA3 Qhb Qfk QbWZ Q4j Qyx QxH QbgR QdU Qb3 Qbmt Qbne QbmU QFt QbNy QbWV QbnN QFh Qat QZ Qhg QT Qag QU QbZ Qan Qvk QaF Qaa QbL Qao Qbj QbR QFv QaE QQ Qa9 QbF Qjq Qac Qai Qb9 QAI QJ QaW Qab Qaj QY QnA QN QkG Qdm QG Qay Qae Qba Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanCreationGuardStorage.
Theorem YgyJ input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun x:S=>Yn4 s x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)en ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->YsV boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yl t=Yl z ->YsV boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->YsV boot t bs pl rows n bo arr tx log buf address msg fence first lo kb/\Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After Reach Gl Low Outside Trace End Stored Old.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall ws item L,Ych a ws bs ->Yhe bs pl bo tx log msg fence L item ->YbK a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbQ a ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ych t ws bs).
{ intros ws item L Placed Gap Ra Ca.
pose proof Stored as(w&q&_&Work&_&_&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Ylq a ws bs item(proj1 Ca)Placed)as(Base&Span).
pose proof(YbJ _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(YgyI input ctxt initial k sys d en z ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(YjF boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- destruct Result as(Rz&Cz&Band).
refine(conj(YcW z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rz) (conj(YcT z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Cz)_)).
apply(Yhn a t ws bs item kb pl rows n bo arr tx log builder msg fence first Ca Placed).
pose proof Ca as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q Bottom Top;rewrite(f_equal memory End:memory t=memory z),(Band q ltac:(lia)Top);apply Outside;lia. }
split.
- destruct Stored as(ws&item&L&Work&PW&Placed&LL&C&Gap&Rows).
destruct(Move ws item L Placed Gap Rows C)as(Rt&Ct&Pt).
exists ws,item,L;exact(conj Work(conj PW(conj Pt(conj LL(conj Ct(conj Gap Rt)))))).
- intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra&Ca).
pose proof Stored as(w&q&_&_&_&Pa&_&C&_).
destruct(live_cache_unique a ws item w q(proj1 Ca)(proj1 C))as(-> & ->).
destruct(Move ws item L Pa(proj1 Gap)Ra Ca)as(Rt&Ct&_);exact(conj Rt Ct).
Qed.
End ScanCreationGuardStorage.
Section ScanCreationGuardDispatch.
Definition YgyK(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s Yfw z/\evaluate(Yfw,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiX z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\ Ybw z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycv bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaB a ev rec/\YaB z ev rec/\ Ypu a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaI a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ YsV start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start last bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem YgyL op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->YgyK start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgyC start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YgyC.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgyF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YggD a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YggX en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YguC input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YgyJ input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(Yfo a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yggq a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
destruct(Ygfo en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(YgwQ start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Sz)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yey z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(YgwQ start last y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgU a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yjg a en bs tx msg fence first owns R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End ScanCreationGuardDispatch.
Section ScanCreationLaunchStorage.
Local Transparent Yi guestAst evaluate.
Lemma YgyM:forallb(fun k=>forallb(Qag.entry_ok k Yd1c)(functions guestAst) &&Qag.keeps_key k Yd1c(Yh guestFn_frame_open))Yro=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst Yi.
Theorem YgyN input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycp s ->YgyK boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YgyK.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yggg Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZj input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNE bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:YnX z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya3 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yro ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)YgyM key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Yn4 s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgxN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YgyE z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Last:Yn4 s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Y98 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbJ _ _ _ _ At);exact(YbJ _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
destruct(Y9A s bs pl rows n bo arr tx log buf address msg fence first lo boot parent kb(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Good E0)as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct Stored as(ws&item&L&Work&PW&Placed&Loc&Prefix&_).
destruct(live_cache_unique z ws item w q(proj1 Prefix) (proj1(proj2(Prior w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;refine(conj Work(conj PW(conj _(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
apply(Yhn z last ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
destruct(Ylq z ws bs item(proj1 Prefix)Placed)as(Bot&Top).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite Keys by(cbn[Yro List.In];auto 8).
destruct Prefix as((_&_&_&_&_&N0&_) &_);exact N0. }
assert(Band0:Yr1 z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1&old1&fresh1&warm1&_&_&Lim1&BT&TF&FM&MF&FH&_).
change(w2n hp1<=scratchStart)in Lim1;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Bot Top Work(proj1 Work)Name Band0 Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Band).
intros q I Jq;rewrite(f_equal fst End:memory last=memory final);apply Band;lia.
Qed.
End ScanCreationLaunchStorage.
End Qbnl.
Module Qbnm.
Import Qt4 Qb9 QbWa Qbmq Qbmr Qbmt Qbn7 QbnV QbnX Qbne Qbnl QbTl Q2M Qbfw QbWZ Qe4 QnS QbWV QbU Qa5.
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
Import Qbm7 QbWa QbWZ QeD QbRx Qzw Qbfw QbbO Qbit QbmD Qbmm Qbmo QC8 QbWV QbmA Qat QT Qaw QZy Qcw Qan FrameIterationWork Qa5 Qcs QaE Qn2 Qbr QaR QQ QaI Qa9 Qb8 Qai QJ QY QN QgC QG Qay Qd2 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Local Abbreviation Valid:=(fun x:S=>Layout x/\G x/\Good x/\Boundary x/\ YeW bs tx msg fence first x/\Y7 x/\Yli x/\FLOOKUP(globals x)Yeo=Some(ValWord kb)).
Lemma YgyO input ctxt s0 k sys lower(x y:S):let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YD bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yh6 start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybc start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->lo<=w2n stop ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Valid x ->Layout y ->Boundary y ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<clock x ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->Yq6 head lower ->G y ->YgwK x packet ->~cache_step x y pl bs msg ->YgwK y packet.
Proof.
intros main Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo Lt Past Credit Gy Clear NoCache.
destruct(YgwI start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb input ctxt s0 k sys lower x y Root Path U P Time KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit DispatchOrder Len Fit B80 AfterLog Addr Pr On Step Again Vx Ly By Low Pl Bo NoCache)as(pc&op&b&Pc&Fetch&Price&Kind&Site&LogDispatchBody&End).
set(a:=Ybg(YaX(dec_clock x))pc)in*.
destruct Vx as(Lx&Gx&GoodX& (_&_&Joint) &ReadX&_).
assert(AtHead:Yve start head a lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists lower,x;exact(conj(N.le_refl _)(conj Pr(conj On(conj Lt(conj eq_refl(conj Past Credit)))))). }
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a eq_refl Gx)as Ga.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y b(eq_sym End)Gy)as Gb.
pose proof(YgwQ start x a bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog eq_refl(YgwV start x bs pl rows n bo arr tx log buf address msg fence first packet kb Lx Clear))as Ca.
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x a eq_refl GoodX)as GoodA.
pose proof(Yn6 bs tx msg fence first x a eq_refl ReadX)as ReadA.
pose proof(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)a eq_refl Joint)as JointA.
assert(Placed:Ycp a).
{ destruct JointA as(_& (ev&rec&_&_&Fr&L&Gap&St&_) &_).
exists ev,rec;exact(conj Fr(conj L(conj Gap St))). }
destruct(Ye8 x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(reached_trans _ _ _ _ _ _ Inside Site)as LogDispatchSite.
apply(YgwW start y bs pl rows n bo arr tx log buf address msg fence first packet kb).
apply(YgwQ start b y bs pl rows n bo arr tx log buf address msg fence first lo kb B80 AfterLog End).
assert(Sponge:w2n YG<=w2n bs)by lia.
subst start.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(Ygwy(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root Path LogDispatchSite Time AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(Ygxe(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root Path LogDispatchSite Time AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(Ygxk(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root Path LogDispatchSite Time AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP _).
refine(YgyD(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _ Path LogDispatchSite)Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(YgyL(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _ Path LogDispatchSite)Time Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(YgyN input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root(reached_trans _ _ _ _ _ _ Path LogDispatchSite)Time Sponge SP B80 AfterLog Ca GoodA Placed). }
lia.
Qed.
End Cleanup.
End Qbnm.
Module Qbnn.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qoh Qhb QaX4 QT Qag QgL QU Qav QaoE QaJ Qip QaoF Qbo Qai Qec Qdh Qaf QJ Qb0 Qw3 QaoB Qix QN Qau QG QcG QeS Qae Qak Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem constructor_cache_placement input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start constructor_tail out/\ reached constructor_tail out(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn out hp/\w2n hp<=w2n Yy/\FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\YbY out hp ws item/\Ycz out hp/\ Ych out ws bs/\ (exists lo hi,Y9X lo hi/\Ysd out ws bs lo hi/\Yn1 start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(Code:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(YcoE input ctxt s0 k sys D Sys)as(h&hdr&si&pl&arr&n&Site&Route&H&Max&Table&Si&Obj&PlLo&PlHi&Arr&Count&Bound&Order&Room&Values).
destruct(reached_header_witness_workspace input ctxt s0 k h D Site)as(heap&ws&bs&item&Ptr&_&_&Bs&Older&Workspaces&Cache&lo&hi&Low&High&Forest&Registry).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Table as(bs' &read&Block&_&_&Below&Fit&_).
rewrite Bs in Block;injection Block as<-.
assert(C:code h=Yi)by exact(YJ _ _ Code _ _ Site).
change(reached(DecCall(strlit "hdr")One(strlit "payload_header")[Var Local(strlit "si")]constructor_tail)h(Yh guestFn_process_unchecked_system_transaction)sys)in Route.
destruct(Ya4 _ _ _ _ Route)as[(Bad&_)|(q&b&Edge&Tail)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Ygh,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->end.
pose proof(YaS _ _(proj1 header_excludes_system)Ygh(set_locals ls(dec_clock h)) (Yh guestFn_process_unchecked_system_transaction)sys C(proj2 header_excludes_system)Tail)as No;discriminate No.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Origin;destruct E as(vs&Args&Lookup&_)end.
change(extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup; [injection Lookup as PC Binds Res;subst;try clear Res|discriminate Lookup].
lazymatch goal with Run:evaluate(Ygh,?entry)=(Some(panSem.Return ?rv),?fin) |- _=>set(en:=entry)in*;set(ret:=rv)in*;set(last:=fin)in*;rename Run into Main end.
assert(At:reached QG.entry_call start Ygh en)by(eapply reached_child;[exact Site|eapply bound_run;exact Origin]).
assert(Arg:Ya en(strlit "si")si)by reflexivity.
pose proof(Yay _ _ _ _ Tail)as Time;change(clock sys<=clock last)in Time.
pose proof(proj2(proj2(proj2 Forest)))as RegistryCeiling.
destruct(YdsK input ctxt s0 k en last hdr si pl arr n ret lower hi ws bs item lo hi D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Cache Forest(proj1 Registry)RegistryCeiling(proj1(proj2 Registry))Older ltac:(lia)Prior Saved Main ltac:(lia))as(hp&Hp&Span&New&Graph&Keep).
set(out:=set_var(strlit "hdr")ret(set_locals(locals h)last)).
exists out,hp,ws,bs,item;split;[eapply reached_child;[exact Site|exact Edge]|split;[exact Tail|]].
split;[exact Hp|split;[exact(proj2 Span)|]].
split.
+change(FLOOKUP(globals last)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 block_pointer_after_init)(Ygh,en)C eq_refl _ _ Main);exact Bs.
+split;[exact Older|split;[exact Workspaces|split;[exact New|]]].
pose proof(YcoW input ctxt s0 k en last hdr si pl arr n ret lower D At H Max Table Arg Obj PlLo PlHi Arr Count Bound Order Room Values Prior Saved Main ltac:(lia))as BlockTable.
split.
*change(Ycz last hp).
exact(Yqe last last hdr hp BlockTable(proj1 Span)eq_refl eq_refl(fun _ _ _=>eq_refl)).
*split.
{ destruct(header_cache_placement input ctxt s0 k h D Site ws bs(proj1 Cache)Bs)as(l&r&Min&Placed).
exists l,r;split;[exact Min|].
pose proof Cache as(_& (_&Slot) &_&Gap&_).
pose proof(Older(Yq item)88(or_introl(conj eq_refl eq_refl)))as Space.
apply(YrD h out ws bs l r(Yq item)Placed Slot Gap).
intros a LowA HighA;exact(Keep a ltac:(lia)ltac:(lia)). }
exists lo,hi;split;[exact(conj Low High)|split;[exact Graph|]].
assert(WsFit:w2n ws+8<=w2n hdr).
{ pose proof Cache as(_&_&_&Record&_).
pose proof(Older(Yq item)88(or_introl(conj eq_refl eq_refl)))as Space;lia. }
destruct(evaluate_invariants _ _ _ _ Main)as(Domain&_&Endian&_).
change(Yn1 start last ws lo hi).
exact(YH6 start en last ws lo hi Registry Domain Endian(Keep ws RegistryCeiling WsFit) (fun a Low High=>Keep a Low ltac:(lia))).
Qed.
End Qbnn.
Module Qbno.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbM Qg7 QaD Qbnn Qoh Qhb QaX4 QT Qag QgL Qaw Qav Qbj Qah Qa8 QaoF QRa Qbo QQ Qac Qai Qdh Qaf QJ Qb0 Qw3 QN Qau QG QcG QnX QiF QiE Qae Q8I Qas Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Lemma placed_cache_frame {F}(s t:state 64 F)hp ws bs item:YbY s hp ws item ->Ych s ws bs -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ych t ws bs.
Proof.
intros(_& (_&Slot) &_&Gap&Ready)(lo&hi&Min&Placed)Keep.
exists lo,hi;split;[exact Min|].
apply(YrD s t ws bs lo hi(Yq item)Placed Slot Gap).
pose proof(proj2(Ydn s hp item(Yq item)88 Ready(or_introl(conj eq_refl eq_refl))))as Space.
intros a L U;apply Keep;lia.
Qed.
Local Example constructor_hash_shape:QgL.constructor_tail=Seq Skip YpZ.
Proof. vm_compute;reflexivity. Qed.
Local Lemma constructor_route_after_skip {F}(s sys:state 64 F):reached QgL.constructor_tail s(Yh guestFn_process_unchecked_system_transaction)sys ->reached YpZ s(Yh guestFn_process_unchecked_system_transaction)sys.
Proof.
rewrite constructor_hash_shape.
intros Visit;destruct(Ya4 _ _ _ _ Visit)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(p&u&SkipStep&_)];[discriminate Bad|inversion SkipStep].
- match goal with Run:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<-;exact Tail end.
Qed.
Local Example hash_prefix_retains_witness_pointer:keeps_key(strlit "ws")Ynm YpZ=true.
Proof. vm_compute;reflexivity. Qed.
Local Example hash_prefix_retains_block_pointer:keeps_key(strlit "bs")Ydu YpZ=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_versioned input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yr3 t/\ reached Yr3 t(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 t/\Yn t hp/\w2n hp<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\YbY t hp ws item/\Ycz t hp/\ Ych t ws bs/\ (exists lo hi,Y9X lo hi/\Ysd t ws bs lo hi/\Yn1 start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(constructor_cache_placement input ctxt s0 k sys lower D Sys Cut Prior Saved)as(out&hp&ws&bs&item&Ctor&Desc&H&Max&Bs&Older&Workspace&Cache&Read&Placed&lo&hi&SourceLow&Forest&Registry).
assert(At:reached QG.entry_call start YpZ out).
{ rewrite constructor_hash_shape in Ctor.
eapply reached_child;[exact Ctor|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(constructor_route_after_skip out sys Desc)as Route.
destruct(Ycqc start out sys hp lower M(Yab _ _ _ D)At Route(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read Prior Saved Cut)as(t&Vvh&Prefix&End&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Dom:memaddrs t=memaddrs out).
{ rewrite(proj2(path_mapped _ _ _ _ M Vvh)),(proj2(path_mapped _ _ _ _ M At));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _ C hash_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C hash_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact Vvh|split;[exact End|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YzS out t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yqe t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+split.
{ apply(placed_cache_frame out t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
*refine(Y2R out t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(YUM _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YH6 start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
Local Example versioned_prefix_retains_witness_pointer:keeps_key(strlit "ws")Ynm Yr3=true.
Proof. vm_compute;reflexivity. Qed.
Local Example versioned_prefix_retains_block_pointer:keeps_key(strlit "bs")Ydu Yr3=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_validation input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yno t/\ reached Yno t(Yh guestFn_process_unchecked_system_transaction)sys/\ Y7 t/\Yn t hp/\w2n hp<=w2n Yy/\FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\YbY t hp ws item/\Ycz t hp/\ Ych t ws bs/\ (exists lo hi,Y9X lo hi/\Ysd t ws bs lo hi/\Yn1 start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(placed_cache_at_versioned input ctxt s0 k sys lower D Sys Cut Prior Saved)as(b&hp&ws&bs&item&Vvh&End&Ab&H&Max&Bs&Older&Workspace&Cache&Read&Placed&lo&hi&SourceLow&Forest&Registry).
destruct(Ycqf start b sys hp M Vvh End Ab(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Read)as(t&At&Prefix&Rest&Arenas& (stop&Ptr&Grow&Limit) &_&Keep&Table).
pose proof(YJ _ _(proj1 M)_ _ Vvh)as C.
assert(Dom:memaddrs t=memaddrs b).
{ rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2(path_mapped _ _ _ _ M Vvh));reflexivity. }
pose proof(reached_byte_order _ _ _ _ Prefix)as Byte.
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _ C versioned_prefix_retains_witness_pointer Prefix))as WsKeep.
pose proof(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C versioned_prefix_retains_block_pointer Prefix))as BsKeep.
exists t,stop,ws,bs,item;split;[exact At|split;[exact Rest|split;[exact Arenas|]]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- apply(YzS b t hp stop ws item Cache Grow Dom Byte WsKeep).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B].
- split.
+exact(Yqe t t hp stop Table Grow eq_refl eq_refl(fun _ _ _=>eq_refl)).
+split.
{ apply(placed_cache_frame b t hp ws bs item Cache Placed).
intros a A B;apply Keep;[pose proof(proj1 Workspace);lia|exact B]. }
exists lo,hi;split;[exact SourceLow|split].
*refine(Y2R b t ws bs hp lo hi Forest H(ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep _).
intros a Low High;apply Keep;[pose proof(proj1 Workspace);lia|exact High].
*pose proof(YUM _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
refine(YH6 start _ t ws lo hi Registry Dom Byte _ _).
{ apply Keep;[pose proof(proj1 Registry);lia|exact Fit]. }
intros a Low High;apply Keep;[pose proof(proj1 Registry);lia|lia].
Qed.
End Qbno.
Module Qbnp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qhb Qbno QaX4 QT Qaw Qav Qah Qia QaoF Qbo Qlh QQ Qac Qai QAp QJ Qb0 Qw3 QN Qau QG QcG Qdk QeS Qae Qak QaoG QaY6 Qaz Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example validation_digit_observer:YdsG(YkW "validate_header")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example validation_digit_mark:YkW "validate_header" Yno=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_environment input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists out hp ws bs item,reached QG.entry_call start Yox out/\ reached Yox out(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn out hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals out)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\ YbY out hp ws item/\ Ycz out hp/\ Ych out ws bs/\ (exists lo hi,Y9X lo hi/\Ysd out ws bs lo hi/\Yn1 start out ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yab _ _ _ D)as Base.
destruct(placed_cache_at_validation input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next& (h&fp&sp&P&O) &H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&Registry).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
destruct(YdsI start s(YkW "validate_header")Yno M Base(YG6 _ _ D)validation_digit_observer validation_digit_mark Visit)as(digits&DigitOrigin&W&_).
pose proof Workspace as(Sponge&_& (d&Orig&Below) &_).
unfold Yn in Orig,DigitOrigin.
pose proof(eq_trans(eq_sym DigitOrigin)Orig)as SameDigits;injection SameDigits as<-.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(Ycqt start s M Base Visit)as Scratch.
change(reached(Seq YIN Yox)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&u&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaS _ _(proj1 header_excludes_system)YIN _ _ sys(proj1 Ms)eq_refl Rest)as Bad;discriminate Bad.
- match goal with E:evaluate(YIN,s)=(None,_) |- _=>pose proof E as Normal;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Run&_& ->)end.
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YxF,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YxF en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|]].
exact(Ykw _ _ _ _ Normal). }
pose proof(Ycsq start en digits M At W)as Writes.
destruct(YdsQ en mid _ fp sp digits ws bs item lo hi rv Ms P O Scratch Sponge Below Bs Older Cache Tab Forest Writes Run)as(stop&Ptr&Grow&Limit&Record&Own&Read&Graph&Keep).
exists(set_locals(locals s)mid),stop,ws,bs,item.
split;[eapply reached_child;[exact Visit|exact Edge]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[exact Record|split;[exact Older|split;[exact Workspace|]]]]].
split;[exact Own|split;[exact Read|]].
pose proof(YUM _ _ _ _ Cache)as Fit.
pose proof(proj2(proj2(proj2 Forest)))as Ceiling.
pose proof(proj1 Registry)as SpongeHi.
pose proof(proj1(proj2(proj2 Registry))digits DigitOrigin)as DigitsHi.
split.
{ apply(placed_cache_frame s mid _ ws bs item Cache Placed).
intros a L U;apply Keep;lia. }
exists lo,hi;split;[exact SourceLow|split;[exact Graph|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(Yn1 start mid ws lo hi).
refine(YH6 start en mid ws lo hi Registry Domain Byte _ _).
{ apply Keep;lia. }
intros a Low High;apply Keep;lia.
Qed.
End Qbnp.
Module Qbnq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qhb Qbnp Qbno Qcz QbX QaX4 QT Qag Qby Qaw Qiy QhW Qav Qbj Qdd Qbp Qah QaJ QaoF QRa Qbo QeA QbE QQ Qac Qai Qdh Qaf QJ Qb0 QaS Qw3 QY QN Qau QG QcG QnX QeS Qae Qak QhV Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example environment_keeps_witness_pointer:keeps_key(strlit "ws")Ynm(before_mark(YkW "execute_block")Yox)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_execute_suffix input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists t hp ws bs item,reached QG.entry_call start Yzg t/\ reached Yzg t(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn t hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\ YbY t hp ws item/\ Ycz t hp/\ Ych t ws bs/\ (exists lo hi,Y9X lo hi/\Ysd t ws bs lo hi/\Yn1 start t ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yab _ _ _ D)as Base.
destruct(placed_cache_at_environment input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Ycsu start s lower M Base Prior Saved Visit ltac:(pose proof(Yay _ _ _ _ Next);lia))as(h&fp&sp&P&O).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
destruct(Ycss _ s sys(proj1 Ms)Next)as(t&Path&Rest).
pose proof(YdG _ _ _ _ _ Path)as At.
destruct execute_from_setup as(_&U&Check&_).
destruct(YfM _ _ _ _ _(Yts _ _ _ _ _ _ _ U Check(proj1 Ms)Path))as(last&Run&Mg).
pose proof(f_equal snd Mg:globals last=globals t)as G.
pose proof(f_equal fst Mg:memory last=memory t)as Data.
assert(Credit:YaK(w2n h)(globals t)).
{ rewrite<-G;refine(Yql _(Ytj _)_(YbJE _) (before_mark(YkW "execute_block")Yox)_ s last None Ms _ Run Logic.I).
- vm_compute;reflexivity.
- exists h;exact(conj(proj1 P)(conj(N.le_refl _)Max)). }
destruct Credit as(stop&Ptr&Grow&Limit).
assert(WsKeep:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ rewrite<-G;exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 Ms)environment_keeps_witness_pointer _ _ Run). }
assert(BsKeep:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ rewrite<-G;exact(Yap _ _(proj1 block_pointer_after_init) (before_mark(YkW "execute_block")Yox,s)(proj1 Ms)eq_refl _ _ Run). }
assert(Keep:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low;rewrite<-Data;exact(Ycp8 s last h fp sp Ms P O Run a Low). }
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Ms At));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ At)as Byte.
exists t,stop,ws,bs,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- exact(YzS s t h stop ws item Cache Grow Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split.
+exact(Yqe s t h stop Tab Grow BsKeep Dom(fun a _ Low=>Keep a Low)).
+split;[exact(placed_cache_frame s t h ws bs item Cache Placed(fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
*exact(Y2R s t ws bs h lo hi Forest(proj1 P) (ex_intro _ stop(conj Ptr(conj Grow Limit)))BsKeep WsKeep(fun a _ Low=>Keep a Low)).
*pose proof(YUM _ _ _ _ Cache)as Fit.
exact(YH6 start s t ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
Theorem placed_cache_at_execute_body input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists en hp ws bs item,reached QG.entry_call start Yi5 en/\ reached Yi5 en(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn en hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\ (forall b len,YV item b len ->w2n b+len<=w2n bs) /\ Ya5 start ws/\ YbY en hp ws item/\ Ycz en hp/\ Ych en ws bs/\ (exists lo hi,Y9X lo hi/\Ysd en ws bs lo hi/\Yn1 start en ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
destruct(placed_cache_at_execute_suffix input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&item&Visit&Next&Facts).
assert(Cs:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YJ _ _ Cs _ _ Visit)as C.
change(reached(Seq YoY Yauo)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
- destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(p&en&Call&Rest)];[discriminate Bad|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yi5,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,hp,ws,bs,item;split;[eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]|].
exact(conj Rest Facts).
- pose proof(YaS _ _(proj1 header_excludes_system)Yauo _ _ sys(YfB _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End Qbnq.
Module Qbnr.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbnq Qhb Qbno Qiu Qb7 Qhw QaY9 QbX QaX4 QT Qag Qaw Qav Qbj Qah QaJ QaoF QRa Qbo QbE QQ QaZH Qac Qai Qcj QJ Qb0 QaS Qw3 QY QN Qau QG QcG QnX QeS Qae QiR Qas Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example execute_block_keeps_witness_pointer:keeps_key(strlit "ws")Ynm Yi5=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_builder input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start YvR b/\ reached YvR b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn b hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ Ya5 start ws/\ YbY b hp ws item/\ YJA b bo bo/\ Ych b ws bs/\ (exists lo hi,Y9X lo hi/\Ysd b ws bs lo hi/\Yn1 start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(Yab _ _ _ D)as Base.
destruct(placed_cache_at_execute_body input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hp&ws&bs&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Tab&Placed&lo&hi&SourceLow&Forest&Registry).
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya4 _ _ _ _ R1)as[(Bad&_)|(q&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
change(Yn s hp)in H.
change(YbY s hp ws item)in Cache.
change(Ycz s hp)in Tab.
change(Yn1 start s ws lo hi)in Registry.
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs))in Bs.
assert(Begin:reached Yi5 en Yas s)by(eapply reached_child;[eapply reached_child;[constructor|exact E1]|exact E2]).
pose proof(reached_trans _ _ _ _ _ _ Visit Begin)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ M Visit)as Men.
assert(A:Y7 s).
{ eapply(Yld Yig start s Yas lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O).
unfold Yn in H;rewrite(proj1 P)in H;injection H as<-.
change(reached(Seq YtA(Seq Yqt YsF))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya4 _ _ _ _ R2)as[(Bad&_)|(q&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)YtA _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya4 _ _ _ _ R3)as[(Bad&_)|(q&out&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)Yqt _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with Alloc:evaluate(YtA,s)=(None,?mid),Clear:evaluate(Yqt,?mid)=(None,?out) |- _=>set(output:=out)in*;destruct(Yct9 s mid output bo bo fp sp Ms P O(N.le_refl _)Tab Alloc Clear)as(Out&Room&Pa&Oa&KeepTable);destruct(Ycwm s mid output bo bo fp sp Ms P O(N.le_refl _)Alloc Clear)as(_&BsClear&KeepClear)end.
assert(Ready:YJA output bo bo).
{ split;[exact Out|split;[apply N.le_refl|split;[|exact KeepTable]]].
exists(Yac bo(n2w 88));exact(conj(proj1 Pa)(conj Room(proj1(proj2 Oa)))). }
assert(After:reached Yi5 en YsF output)by(eapply reached_child;[eapply reached_child;[exact Begin|exact E3]|exact E4]).
pose proof(path_mapped _ _ _ _ Men After)as Mo.
destruct(Ycwl _ output sys bo bo Mo Ready R4)as(b&Path&Tail&Layout& (_&BsFactory&KeepFactory)).
pose proof(reached_trans _ _ _ _ _ _ After Path)as Reached.
pose proof(Layout)as(_&_& (stop&Ptr&Grow&Limit) &_).
assert(Dom:memaddrs b=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ Men Reached));symmetry;exact(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Reached)as Byte.
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Men)execute_block_keeps_witness_pointer Reached))as WsKeep.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact Reached]|split;[exact Tail|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsFactory,BsClear|split;[exact Older|split;[exact Workspace|]]]]].
assert(Keep:forall addr,w2n addr+8<=w2n bo ->memory b addr=memory s addr)by(intros addr Space;rewrite KeepFactory,KeepClear by exact Space;reflexivity).
split.
- exact(YzS s b bo stop ws item Cache ltac:(lia)Dom Byte WsKeep(fun a _ Low=>Keep a Low)).
- split;[exact Layout|].
split;[exact(placed_cache_frame s b bo ws bs item Cache Placed(fun a _ Low=>Keep a Low))|].
exists lo,hi;split;[exact SourceLow|split].
+assert(Frontier:YaK(w2n bo)(globals b))by(exists stop;split;[exact Ptr|lia]).
assert(Key:FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(now rewrite BsFactory,BsClear).
exact(Y2R s b ws bs bo lo hi Forest(proj1 P)Frontier Key WsKeep(fun a _ Low=>Keep a Low)).
+pose proof(YUM _ _ _ _ Cache)as Fit.
exact(YH6 start s b ws lo hi Registry Dom Byte(Keep ws Fit) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End Qbnr.
Module QJW.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbnr Qhb Qbno Qb2 Qiu Qhw QaX4 QT Qag Qaw Qav Qah QaJ QaoF QRa Qbo Qfq QbE QQ Qac Qai QJ Qb0 QaS Qw3 Qf3 QY QN Qau QG QnX QeS Qae Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma builder_rows_before_buffer {F}(s:state 64 F) (rows:list builder_table)lo buf:initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof.
revert lo;induction rows as[|r rows IH];intros lo Init;[exact Init|].
destruct Init as(stop&_&Room&_&Rest);specialize(IH stop Rest);lia.
Qed.
Local Example builder_prefix_keeps_witness_pointer:keeps_key(strlit "ws")Ynm YvR=true.
Proof. vm_compute;reflexivity. Qed.
Theorem placed_cache_at_beacon input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b hp ws bs bo item,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yn b hp/\ w2n hp<=w2n Yy/\ FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) /\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ Ya5 start ws/\ YbY b hp ws item/\ YJA b bo bo/\ YT3 b(w2n bo+88) /\ Ych b ws bs/\ (exists lo hi,Y9X lo hi/\Ysd b ws bs lo hi/\Yn1 start b ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
destruct(placed_cache_at_builder input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hp&ws&bs&bo&item&Visit&Next&H&Max&Bs&Older&Workspace&Cache&Layout&Placed&fLo&fHi&WitnessLow&Forest&Registry).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YctH start s lower M(Yab _ _ _ D)Prior Saved Visit ltac:(pose proof(Yay _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&ret&E&Tail)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)YOZ _ _ _(proj1 Ms)eq_refl Tail)as Bad;discriminate Bad. }
destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(q&out&Sk&Rest)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaS _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfB _ _ _ _(proj1 Ms)E)eq_refl Rest)as Bad;discriminate Bad. }
match goal with Run:evaluate(panLang.Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in Run;injection Run as<- end.
match goal with Run:evaluate(YOZ,s)=(None,?st)|-_=>set(b:=st)in*;pose proof(YctI s b bo bo Ms A Layout Run)as Out;destruct(Ycwp s b(w2n hp)Ms A(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(Regions&lo&Low&_&BsKeep&Keep);pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte end.
pose proof Regions as(origin&buf&stop&Front&Ptr&Align& (Room&Limit) &Key&Tables).
pose proof(builder_rows_before_buffer b builder_rows origin buf Tables)as Grow.
assert(At:reached YvR s YaO b).
{ rewrite bal_site_shape;eapply reached_child;[eapply reached_child;[constructor|exact E]|exact Sk]. }
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)builder_prefix_keeps_witness_pointer At))as WsKeep.
pose proof Layout as(_&_& (cursor&Current&End&_) &_).
unfold Yn in H;rewrite H in Current;injection Current as<-.
exists b,stop,ws,bs,bo,item;split;[eapply reached_trans;[exact Visit|exact At]|split;[exact Rest|]].
split;[exact Ptr|split;[exact Limit|split;[now rewrite BsKeep|split;[exact Older|split;[exact Workspace|]]]]].
split.
- refine(YzS s b hp stop ws item Cache ltac:(lia)Dom Byte WsKeep _).
intros addr _ Bound;apply Keep;lia.
- split;[exact Out|].
split.
+exists origin,buf,stop;split;[lia|exact(conj Ptr(conj Align(conj(conj Room Limit)(conj Key Tables))))].
+split.
{ apply(placed_cache_frame s b hp ws bs item Cache Placed);intros a L U;apply Keep;lia. }
exists fLo,fHi;split;[exact WitnessLow|split].
*assert(Frontier:YaK(w2n hp)(globals b))by(exists stop;split;[exact Ptr|lia]).
refine(Y2R s b ws bs hp fLo fHi Forest H Frontier BsKeep WsKeep _).
intros addr A0 B0;apply Keep;lia.
*pose proof(YUM _ _ _ _ Cache)as Fit.
exact(YH6 start s b ws fLo fHi Registry Dom Byte(Keep ws ltac:(lia)) (fun a _ High=>Keep a ltac:(lia))).
Qed.
End QJW.
Module Qbns.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qm0 QRa Qb0 Qcx QnX QcR QcQ Qg5 Qhu Qcr Qai Qag Qav QG QJ Qaf QN QT QY Qae Qad QaX3 QFo.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example witness_decode_keeps_cache_pointer:keeps_key(strlit "ws")Ynm after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgyP input ctxt s0 k sys en last lower hp base ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn en base ->w2n hp<=w2n base<=w2n Yy ->Ya5 start ws ->YbY en hp ws item ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->exists stop,Yn last stop/\ w2n base<=w2n stop<=w2n Yy/\ YbY last stop ws item/\ (forall lo hi,YGF en ws hp lo hi ->YGF last ws hp lo hi) /\ YXz start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit&Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(YJ _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge&_&_& (nib&Startup&Room)).
assert(Ptr:FLOOKUP(globals en)YaF=Some(ValWord nib)).
{ rewrite(Yj3 input ctxt s0 k sys after_block_read en D Sys Visit);exact Startup. }
destruct(YhV after_block_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop&Stop&Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (after_block_read,en)Ce witness_decode_keeps_cache_pointer _ _ Run)as WsKeep.
assert(Wide:YXz start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front&Below& (saved_nib&Binding&Old)).
rewrite Startup in Binding;injection Binding as<-.
apply(YkD en last addr ret Ce);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last base nib addr lower ret D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YzS en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Ycnm en last ws hp lo hi Forest WsKeep Keep).
Qed.
End Qbns.
Module Qbnt.
Import Qat.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qbns QRa Qb0 Qcx QnX Qck Qvu QjH QcQ QbC Qai Qag Qav QQ QG QaW QJ QN QT Qac QY Qah Qae Qa7 Qau Qar Qan Qab QU QaX3 QFo.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Lemma YgyQ {F}(s:state 64 F)hp ceiling ws item:YbY s hp ws item -> (forall b len,YV item b len ->w2n b+len<=w2n ceiling) ->YbY s ceiling ws item.
Proof.
intros(Ws&Slot&Size&Older&Base&Key&Wide&Half&Ak&An&Ao&End&Shape)Bound.
pose proof(Bound(array_order(table_arrays_at item)) ((Yc9(table_arrays_at item)+1)*8) (or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))as NewEnd.
exact(conj Ws(conj Slot(conj Size(conj Older(conj Base(conj Key(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj NewEnd Shape)))))))))))).
Qed.
Lemma YgyR {F}(s t:state 64 F)hp ws item:Yl t=Yl s ->YbY s hp ws item ->YbY t hp ws item.
Proof.
intros Eq Own;apply(YdsJ s t hp ws item);[| | | |exact Own].
- exact(f_equal(@memaddrs _ _)Eq).
- exact(f_equal(@be _ _)Eq).
- exact(f_equal(@memory _ _)Eq).
- exact(f_equal(@globals _ _)Eq).
Qed.
Local Example block_mark_keeps_cache_pointer:keeps_key(strlit "ws")Ynm(Yh guestFn_record_pre_state_read)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgyS {F}(s t:state 64 F)ws hp lo hi:Yl t=Yl s ->YGF s ws hp lo hi ->YGF t ws hp lo hi.
Proof.
intros Data Forest;unfold YGF in*.
rewrite(f_equal(@memory _ _)Data:memory t=memory s),(f_equal(@globals _ _)Data:globals t=globals s).
exact Forest.
Qed.
Theorem YgyT input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 st bs pl rows n bo arr tx log builder ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->Ya5 start ws ->YbY st bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->YbY last bs ws item/\ (forall lo hi,YGF st ws bs lo hi ->YGF last ws bs lo hi) /\ YXz start st last bs.
Proof.
intros D start Sys Visit Prior Saved Group Addr Low High Workspace Cache Older Run Cut.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Ms.
destruct(Yqj block_lookup_tail st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Frame|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtWitness&Read&Exit)].
- split;[exact(YgyR st last bs ws item Frame Cache)|].
split;[|exact(Yd7B start st last bs Frame)].
intros lo hi Forest;exact(YgyS st last ws bs lo hi Frame Forest).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
assert(Ge:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd3M en fin bs pl rows n bo arr tx log builder target v Me Ge Low High Key Mark)as(Active&Keep).
pose proof(YgyR st en bs ws item Entry Cache)as Input.
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Yh guestFn_record_pre_state_read,en) (proj1 Me)block_mark_keeps_cache_pointer _ _ Mark)as WsKeep.
assert(OlderWords:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybz;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88.
lia. }
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory fin a=memory en a).
{ intros a A B;apply OlderWords;[|exact B].
pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia. }
pose proof(YzS en fin bs bs ws item Input(N.le_refl _)Dom Byte WsKeep Words)as Cached.
assert(Cbefore:YbY before bs ws item)by(exact(YgyR fin before bs ws item Next Cached)).
destruct Active as(hp&old&fresh&H&_&Max&BsFit&TxFit&_).
assert(Hp:Yn before hp)by(change(Yn(Yl before)hp);rewrite Next;exact H).
pose proof(YaP _ _ _ _ AtWitness)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
destruct(YgyP input ctxt s0 k sys before done_ lower bs hp ws item rv D Sys(reached_trans _ _ _ _ _ _ Visit AtWitness)Prior Saved Hp ltac:(lia)Workspace Cbefore Read ltac:(lia))as(stop&_&_&Post&Preserve&Decoded).
split.
+exact(YgyR done_ last bs ws item Exit(YgyQ done_ stop bs ws item Post Older)).
+split.
*intros lo hi Forest.
apply(YgyS done_ last ws bs lo hi Exit),Preserve.
apply(YgyS fin before ws bs lo hi Next).
refine(Ycnm en fin ws bs lo hi _ WsKeep Words).
exact(YgyS st en ws bs lo hi Entry Forest).
*refine(Yd7A start st en last bs(Yd7B start st en bs Entry)_).
refine(Yd7A start en fin last bs(Yd7C start en fin bs Dom Byte OlderWords)_).
refine(Yd7A start fin before last bs(Yd7B start fin before bs Next)_).
exact(Yd7A start before done_ last bs Decoded(Yd7B start done_ last bs Exit)).
Qed.
End Qbnt.
Module Qbnu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qbnt Q7j QyB Q66 QRa Qb0 Qcx QnX Qck QcQ QbC Qai Qag Qav QG QJ Qaf QN QT Qae Qa7 Qau Qan Qab QU Qay QaoK Qac2 Qk4 QdT Qdz Qb2 QaX4 QaX3 QFo Qw3 QaoF.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Example system_keeps_cache_pointer:keeps_key(strlit "ws")Ynm(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgyU input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->Ya5 start ws ->YbY sys bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\ lower<=clock last/\ Ya st(strlit "addr")target/\ w2n(YD bs)+64<=w2n tx/\ 96<=w2n target/\ w2n target+24<=w2n bs/\ Ya2 st bs pl rows n bo arr tx log builder/\ YbY st bs ws item/\ Ya2 last bs pl rows n bo arr tx log builder/\ YbY last bs ws item/\ (exists result,Yl result=Yl last/\ Yd5j sys result fin target ret) /\ (forall lo hi,YGF sys ws bs lo hi ->YGF st ws bs lo hi/\YGF last ws bs lo hi) /\ YXz start sys st bs/\YXz start sys last bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Yd5l input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys Prior Saved Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Visit&Read&Enough&Addr&KeyEnd&Low&High&Active& (origin&Origin&Words) &Continuation).
pose proof Init as(hp&hlog&builder_base&buf&items&H&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Origin;rewrite Origin in H;injection H as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as(_&_&Fits).
destruct(Words ltac:(unfold sourceBase in Base;lia))as(_&Dom&Byte&Keep).
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(YJ _ _ C _ _ Sys)system_keeps_cache_pointer Visit))as WsKeep.
assert(Lo:88<=w2n ws)by(pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia).
assert(Cached:YbY st bs ws item).
{ refine(YzS sys st bs bs ws item Cache(N.le_refl _)Dom Byte WsKeep _).
intros a A B;apply Keep;lia. }
pose proof(YgyT input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv ws item D Sys Visit Prior Saved Active Addr Low ltac:(lia)Workspace Cached Older Read Enough)as(After&Preserve&OlderAfter).
assert(Sponge:w2n YG<=w2n bs).
{ pose proof Cache as(_&_&_&OlderRecord&_).
pose proof(Older(Yq item)88(or_introl(conj eq_refl eq_refl)))as Bound.
pose proof(proj1 Workspace);lia. }
assert(Time:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd5p input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D Sys Visit Prior Saved Active Sponge Addr Low ltac:(lia)Read Time)as Final.
exists st,last,rv,target,tx,log,builder;split;[exact Visit|split;[exact Read|split;[exact Enough|]]].
split;[exact Addr|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Active|]]]]].
split;[exact Cached|split;[exact Final|split;[exact After|split;[exact Continuation|]]]].
split.
- intros lo hi Forest.
assert(In:YGF st ws bs lo hi).
{ refine(Ycnm sys st ws bs lo hi Forest WsKeep _).
intros a A B;apply Keep;lia. }
exact(conj In(Preserve lo hi In)).
- assert(Frame:YXz start sys st bs).
{ apply(Yd7C start sys st bs Dom Byte).
intros a Minimum Old;apply Keep;lia. }
exact(conj Frame(Yd7A start sys st last bs Frame OlderAfter)).
Qed.
Theorem YgyV input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first bs pl rows n bo arr ws item,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)first/\Yl first=Yl b/\ (first=sys \/Y2N Yk3 b Yoh first sys) /\ sourceBase<=w2n bs/\ FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs) /\ YGD first bs pl rows n bo arr/\ w2n bs+80<=w2n(YD bs) /\Ya5 start ws/\ YbY first bs ws item/\ (forall p len,YV item p len ->w2n p+len<=w2n bs) /\ (exists lo hi,Y9X lo hi/\Ysd first ws bs lo hi/\Yn1 start first ws lo hi).
Proof.
intros D start Sys Cut Prior Saved.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Yd66 input ctxt s0 k sys lower D Sys Cut Prior Saved)as(b&first&bo&arr&pl&rows&n&bs&Visit&At&Frame&Branch&_&Inputs&KeyOrder&Tables).
destruct(YdsV input ctxt s0 k sys lower D Sys Cut Prior Saved)as(c&hp&ws&owner&output&item&Other&_&_&_&Bs&Older&Workspace&Cache&_&_&lo&hi&SourceLow&Forest&Registry).
pose proof(Yfl start c b C Other Visit)as Same;subst c.
pose proof(f_equal(@globals _ _)Frame:globals first=globals b)as Global.
assert(Bslot:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs)).
{ rewrite Global;exact(proj1(proj2 Inputs)). }
rewrite Global,Bs in Bslot;injection Bslot as<-.
pose proof Cache as(_&_&_&_&Ready&_).
pose proof(Older(Yq item)88(or_introl(conj eq_refl eq_refl)))as Bound.
exists b,first,owner,pl,rows,n,bo,arr,ws,item;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Branch|]]]].
split;[lia|split;[now rewrite Global|split;[exact Tables|split;[exact KeyOrder|split;[exact Workspace|]]]]].
split.
- exact(YgyR b first owner ws item Frame(YgyQ b hp owner ws item Cache Older)).
- split;[exact Older|].
exists lo,hi;split;[exact SourceLow|split].
+pose proof(f_equal(@memory _ _)Frame:memory first=memory b)as Mem.
unfold Ysd,YGF in*;rewrite Mem,Global;exact Forest.
+refine(YH6 start b first ws lo hi Registry(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)_ _).
*exact(f_equal(fun x=>memory x ws)Frame).
*intros a _ _;exact(f_equal(fun x=>memory x a)Frame).
Qed.
End Qbnu.
Module Qbnv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbnu Qbnt QjD QDg QhN QA5 QRa Qb0 Qcx QnX Qck QbC Qce Qay Qdh Qai Qag Qav QQ QG QJ QN QT Qac QY Qah Qaw Qau Qan Qab QaX3 QFo.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example returning_get_code_keeps_cache_pointer:keeps_key(strlit "ws")Ynm(Yh guestFn_get_code)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgyW input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->w2n bs+80<=w2n(YD bs) ->Ya5 start ws ->YbY sys bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->exists ready last tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys YlY ready/\ evaluate(YlY,ready)=(Some(panSem.Return ret),last) /\ Yl fin=Yl last/\ clock fin=clock last/\ Ya2 ready bs pl rows n bo arr tx log builder/\ YbY ready bs ws item/\ (forall lo hi,YGF sys ws bs lo hi ->YGF ready ws bs lo hi) /\ YXz start sys ready bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(YgyU input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item D Sys Prior Saved Cut Run Base Bs Init Workspace Cache Older)as(st&done_&rv&target&tx&log&builder&_&_&_&_&End&_&_&_&_&Group&After& (result&Frame&lookup&codefin&cv&AtCode&Code&Key& (ready&last&Ready&CodeFrame&Ext&Exit&Time) &Memory) &Preserve&_&OlderLookup).
assert(G:Ya2 result bs pl rows n bo arr tx log builder)by(change(Ya2(Yl result)bs pl rows n bo arr tx log builder);rewrite Frame;exact Group).
pose proof(YgyR done_ result bs ws item Frame After)as Cached.
pose proof G as(hp&old&fresh&Ptr&Al&Max&BsFit&TxFit&B&_).
destruct(Memory hp Ptr Max)as(next&Hn&Span&Ts&Dom&Byte&Keep).
pose proof(reached_trans _ _ _ _ _ _ Sys AtCode)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ml.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as Aln.
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yaj _ _(proj1 block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ _(proj1 Ms)eq_refl AtCode)). }
assert(Act:Ya2 lookup bs pl rows n bo arr tx log builder).
{ apply(Yd2z result lookup bs pl rows n bo arr tx log builder hp next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
assert(WsKeep:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer AtCode))as W.
exact(eq_trans W(eq_trans(proj1 Cache)(eq_sym(proj1 Cached)))). }
assert(CacheLookup:YbY lookup bs ws item).
{ refine(YzS result lookup bs bs ws item Cached(N.le_refl _)Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
destruct(YmX input ctxt s0 k sys _ lookup D Sys AtCode)as(owner&Owner&Buf).
pose proof Act as(h&o&f&_&_&_&_&_&Bslot&_).
rewrite Bslot in Owner;injection Owner as<-.
destruct(Yd5y lookup codefin bs pl rows n bo arr tx log builder cv Ml Act Buf Lo End Code)as(Final&KeepOlder).
destruct(evaluate_invariants _ _ _ _ Code)as(Domain&_&Endian&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (Yh guestFn_get_code,lookup) (proj1 Ml)returning_get_code_keeps_cache_pointer _ _ Code)as WsFinal.
assert(CachedFinal:YbY codefin bs ws item).
{ refine(YzS lookup codefin bs bs ws item CacheLookup(N.le_refl _)Domain Endian WsFinal _).
intros a A Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia|exact Bound]. }
exists ready,last,tx,log,builder;split;[exact Ready|split;[exact Ext|split;[exact Exit|split;[exact Time|]]]].
split.
- change(Ya2(Yl ready)bs pl rows n bo arr tx log builder);rewrite CodeFrame;exact Final.
- split;[exact(YgyR codefin ready bs ws item CodeFrame CachedFinal)|].
split.
+intros lo hi Forest.
apply(YgyS codefin ready ws bs lo hi CodeFrame).
refine(Ycnm lookup codefin ws bs lo hi _ WsFinal _).
2:{ intros a Low Bound;apply KeepOlder;[pose proof(proj1 Workspace);assert(88<=w2n YG)by(vm_compute;discriminate);lia|exact Bound]. }
refine(Ycnm result lookup ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;apply Keep;lia. }
exact(YgyS done_ result ws bs lo hi Frame(proj2(Preserve lo hi Forest))).
+refine(Yd7A start sys done_ ready bs OlderLookup _).
refine(Yd7A start done_ result ready bs(Yd7B start done_ result bs Frame)_).
assert(OlderPrefix:YXz start result lookup bs).
{ apply(Yd7C start result lookup bs Dom Byte).
intros a _ Bound;apply Keep;lia. }
refine(Yd7A start result lookup ready bs OlderPrefix _).
exact(Yd7A start lookup codefin ready bs(Yd7C start lookup codefin bs Domain Endian KeepOlder) (Yd7B start codefin ready bs CodeFrame)).
Qed.
End Qbnv.
Module Qbnw.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbnv Qbnt QR2 QhD QQa QAf QdR QjD Qbt QfF QRa Qb0 Qcx QnX QbC Qay Qby Qai Qag Qav QQ QG QJ QN QT Qac QY Qah Qau Qab Qbj Qak QaX3 QFo.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example constructor_keeps_cache_pointer:keeps_key(strlit "ws")Ynm YlY=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgyX input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->w2n bs+80<=w2n(YD bs) ->Ya5 start ws ->YbY sys bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->exists caller entry returned val,reached(Yh guestFn_process_unchecked_system_transaction)sys YhN caller/\ YbY caller bs ws item/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe entry/\ evaluate(Ybe,entry)=(Some(panSem.Return val),returned) /\ YbY entry bs ws item/\ (forall lo hi,YGF sys ws bs lo hi ->YGF caller ws bs lo hi/\YGF entry ws bs lo hi) /\ YXz start sys caller bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(YgyW input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)as(ready&last&tx&log&builder&Ready&Ext&Exit&Time&Active&Cached&Preserve&OlderCode).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd5s YHh YlY YhN ready last ret returning_system_constructor_path Ext)as(wrapper&end_&Route&Wrap&Frames&Times).
pose proof(YdG _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as At.
pose proof(path_mapped _ _ _ _ Ms At)as Mw.
destruct Active as(hp&old&fresh&Ptr&_&Max&BsFit&TxFit&_).
destruct(Y3a sys ready wrapper hp Ms Mr Ptr Max Ready Route)as(msg&_&_&_&Keep).
assert(Dom:memaddrs wrapper=memaddrs ready)by(now rewrite(proj2 Mw),(proj2 Mr)).
pose proof(reached_byte_order _ _ _ _ From)as Byte.
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mr)constructor_keeps_cache_pointer From))as WsKeep.
assert(CacheWrap:YbY wrapper bs ws item).
{ refine(YzS ready wrapper bs bs ws item Cached(N.le_refl _)Dom Byte WsKeep _).
intros a A Bound;apply Keep;lia. }
pose proof At as Caller.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in At,Wrap.
destruct(YLm _ _ _ _ _ _ _ _ _ _ At Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&Visit&Call&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mw)output_wrapper_decl Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
exists wrapper,entry,returned,val;split;[exact Caller|split;[exact CacheWrap|split;[exact Visit|split;[exact Call|]]]].
split;[exact(YgyR wrapper entry bs ws item eq_refl CacheWrap)|].
split.
- intros lo hi Forest.
assert(Carry:YGF wrapper ws bs lo hi).
{ refine(Ycnm ready wrapper ws bs lo hi(Preserve lo hi Forest)WsKeep _).
intros a Low Bound;apply Keep;lia. }
exact(conj Carry(YgyS wrapper entry ws bs lo hi eq_refl Carry)).
- refine(Yd7A start sys ready wrapper bs OlderCode _).
apply(Yd7C start ready wrapper bs Dom Byte).
intros a _ Bound;apply Keep;lia.
Qed.
End Qbnw.
Module Qbnx.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbnw QacC Qbnt Q7k QXw Q1u QJd QIH Qdt QdR Qbt QaI Qay QRa Qb0 Qcx QnX Qck QbC Qbs Qai Qag Qav QG QaW QJ Qaf QN QT QY Qae Qau Qab Qan QU Qek Qfx Qbg Qfp QmW QaC QDf QlZ Qa9 QZ QaX3 QFo.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Definition YgyY:=outside_names(strlit "process_unchecked_system_transaction"::YB6).
Local Example wrapper_unique_checked:List.forallb(YaG YNP YgyY)(functions guestAst)=true/\ List.forallb(YaG(fun q=>negb(separated YNP YgyY q)) (outside_names YB6))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated YNP YgyY q)) (outside_names YB6)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YgyZ {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys YhN s ->reached(Yh guestFn_process_unchecked_system_transaction)sys YhN t ->s=t.
Proof.
destruct wrapper_unique_checked as(Closed&Inv&Body).
exact(Ydf9 YgyY YNP YhN sys s t Closed Inv Body eq_refl).
Qed.
Lemma Ygya {F}(s t:state 64 F)hp stop limit ws item:table_heap_frame s t hp stop ->w2n limit<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YbY s limit ws item ->YbY t limit ws item.
Proof.
intros Fr Fit Name Cache.
refine(YzS s t limit limit ws item Cache(N.le_refl _) (table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr)Name _).
intros addr _ Room;exact(table_older_words _ _ _ _ Fr addr ltac:(lia)).
Qed.
Local Example wrapper_keeps_cache_pointer:keeps_key(strlit "ws")Ynm Ybe=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")Ynm Ycl=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygyb input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->w2n bs+80<=w2n(YD bs) ->Ya5 start ws ->YbY sys bs ws item -> (forall b len,YV item b len ->w2n b+len<=w2n bs) ->exists en after last frame msg te tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycl en/\ reached Ycl en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ (Ya after(strlit "child")frame/\ Ya after(strlit "msg")msg) /\ opened_child_layout after frame/\YmR after frame/\ Yj after frame 112=panSem.Word msg/\ Yht after msg te/\ Ya2 after bs pl rows n bo arr tx log builder/\ YbY after bs ws item/\ (Yal bs tx/\ w2n YG<=w2n bs) /\ (exists fence first,Yc7 after bs pl rows n bo arr tx log builder msg fence first/\ Ygk after msg bs/\ Ydq after frame msg) /\ (forall lo hi,YGF sys ws bs lo hi ->YGF after ws bs lo hi) /\ YXz start sys after bs.
Proof.
intros D start Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YJ _ _ C _ _ Sys)as Cs.
assert(Floor:w2n YG<=w2n bs).
{ pose proof Cache as(_&_&_&Above&_).
pose proof(Older(Yq item)88(or_introl(conj eq_refl eq_refl)))as End.
pose proof(proj1 Workspace);lia. }
destruct(Yd6b input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys Prior Saved Cut Run Base Bs Init Floor Lo)as(en&mid&frame&msg&te&before&returned&out&tx&log&builder&Visit&Body&Name&Empty&Order&Active& (fence&first&Warm) &Inputs&_&_&_&wrapper&entry&hp&stop&Wrapper&EntryFrame&Entry&In&_&ActEntry&Prefix).
destruct(YgyX input ctxt s0 k sys fin lower bs pl rows n bo arr ret ws item D Sys Prior Saved Cut Run Base Bs Init Lo Workspace Cache Older)as(caller&wrap&fin' &val&Caller&Cached&_&_&_&Preserve&OlderWrap).
assert(Same:caller=wrapper)by(exact(YgyZ sys caller wrapper Cs Caller Wrapper));subst caller.
pose proof(YgyR wrapper entry bs ws item EntryFrame Cached)as CacheEntry.
assert(Fit:w2n bs<=w2n hp).
{ destruct ActEntry as(h&old&fresh&Ptr&_&_&Before&After&_).
unfold Yn in Ptr;rewrite(table_heap_before _ _ _ _ Prefix)in Ptr;injection Ptr as<-;lia. }
pose proof(YJ _ _ Cs _ _ Entry)as Ce.
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _ Ce wrapper_keeps_cache_pointer In))as WsKeep.
pose proof(Ygya entry en hp stop bs ws item Prefix Fit WsKeep CacheEntry)as CacheEn.
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(Yd6e input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D U P(reached_trans _ _ _ _ _ _ Sys Visit)Name Empty Active Body ltac:(lia))as(after&last&At&Ret&Names&Layout&Packet&Link&EmptyAfter&G&h&Fr&Handle).
assert(Fit':w2n bs<=w2n h).
{ destruct Active as(h0&old&fresh&Ptr&_&_&Before&After&_).
unfold Yn in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as<-;lia. }
pose proof(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _(YJ _ _ Cs _ _ Visit)open_process_keeps_cache_pointer At))as WsAfter.
pose proof(Ygya en after h h bs ws item Fr Fit' WsAfter CacheEn)as CacheAfter.
exists en,after,last,frame,msg,te,tx,log,builder;split;[exact Visit|split;[exact At|split;[exact Ret|]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split;[exact G|split;[exact CacheAfter|split;[exact Order|]]].
split.
- exists fence,first;split.
+exact(YDl en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr).
+split;[|exact(Handle fence first Warm)].
exact(Y2B en after msg bs h h Inputs Fr(YQs en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split.
+intros lo hi Forest.
refine(Ycnm en after ws bs lo hi _ WsAfter _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)). }
refine(Ycnm entry en ws bs lo hi _ WsKeep _).
2:{ intros a Low Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
exact(YgyS wrapper entry ws bs lo hi EntryFrame(proj1(Preserve lo hi Forest))).
+refine(Yd7A start sys wrapper after bs OlderWrap _).
refine(Yd7A start wrapper entry after bs(Yd7B start wrapper entry bs EntryFrame)_).
assert(OlderEntry:YXz start entry en bs).
{ apply(Yd7C start entry en bs(table_memory_domain _ _ _ _ Prefix)(table_byte_order _ _ _ _ Prefix)).
intros a _ Bound;exact(table_older_words _ _ _ _ Prefix a ltac:(lia)). }
refine(Yd7A start entry en after bs OlderEntry _).
apply(Yd7C start en after bs(table_memory_domain _ _ _ _ Fr)(table_byte_order _ _ _ _ Fr)).
intros a _ Bound;exact(table_older_words _ _ _ _ Fr a ltac:(lia)).
Qed.
End Qbnx.
Module Qbny.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qhb QdT QJW Qbno Qb2 QaX4 QDf QZ QT QlZ QU Qdz Qan QaoF QaI Qa9 Qfx QmW Qai QbC QJ Qb0 Qab QaS Qbnt Qbnx Qbnu Qfp QY QN QG Qek Qk4 QFo Qcx.
Open Scope N_scope.
Lemma Ygyc {F}(start s t:state 64 F)ws bs item:Ya5 start ws ->YbY s bs ws item ->Ych s ws bs ->YXz start s t bs ->Ych t ws bs.
Proof.
intros(Sponge&_&_&nib&K&Floor)Cache Placed(_&_&Keep).
apply(placed_cache_frame s t bs ws bs item Cache Placed).
intros a L U;apply Keep;split;[lia|split;[exact U|exists nib;split;[exact K|lia]]].
Qed.
Theorem Ygyd input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaO beacon/\ reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yl first=Yl beacon/\ (first=sys \/Y2N Yk3 beacon Yoh first sys) /\ Y9X lo hi/\Ya5 start ws/\ forall selected,reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yl selected=Yl beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists en after last frame msg te tx log builder pl rows n bo arr item fence head,reached(Yh guestFn_process_unchecked_system_transaction)selected Ycl en/\ reached Ycl en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\YmR after frame/\ Yj after frame 112=panSem.Word msg/\Yht after msg te/\ Yc7 after bs pl rows n bo arr tx log builder msg fence head/\ Ygk after msg bs/\Ydq after frame msg/\ Yal bs tx/\w2n YG<=w2n bs/\ YbY after bs ws item/\Ysd after ws bs lo hi/\ Ych after ws bs.
Proof.
intros D start Site Cut Prior Saved.
destruct(YgyV input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&bs&pl&rows&n&bo&arr&ws&item&Beacon&First&Frame&Choice&Base&Bs&Tables&KeyOrder&Workspace&Cache&Older&lo&hi&SourceLow&Forest&Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:Yl selected=Yl first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal(@globals _ _)SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:YGD selected bs pl rows n bo arr)by(change(YGD(Yl selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(YgyR first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(YgyS first selected ws bs lo hi SelectedFrame(proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(Ygyb input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)as(en&after&last&frame&msg&te&tx&log&builder&Entry&At&Ret& (Child&Message) &Open&Packet&Link&Empty&Group&Cached& (Order&Floor) & (fence&head&Active&Inputs&Warm) &Preserve&OlderOpen).
destruct Group as(hp&old&new&Ptr&_&Limit&BsBefore&TxBefore&BsKeep&_).
assert(Alloc:YaK(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:Ysd after ws bs lo hi)by(exact(conj BsKeep(conj Alloc(conj(Preserve lo hi SelectedForest) (proj2(proj2(proj2 Forest))))))).
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Site Cut Prior Saved)as(b&h&w&block&output&q&Other&_&_&_&Name&_&_&W&_&_&Placed&_).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yfl start b beacon C Other Beacon)as ->.
assert(G:globals first=globals beacon)by exact(f_equal(@globals _ _)Frame).
rewrite<-G,Bs in Name;injection Name as<-.
pose proof(proj1 W)as PtrW;rewrite<-G,(proj1 Cache)in PtrW;injection PtrW as<-.
assert(AtFirst:Ych first ws bs).
{ change(Ych(Yl first)ws bs);rewrite Frame;exact Placed. }
pose proof(Ygyc start first after ws bs item Workspace Cache AtFirst(Yd7A start first selected after bs(Yd7B start first selected bs SelectedFrame)OlderOpen))as PlacedAfter.
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End Qbny.
Module Qbnz.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVx QhK Qhx QhF Qcz QaN QaI QaD Qfp QRa Qcx Qaa Qbj Qai QG QJ Qaf QN QT QxX Qba Qcf QTe QaX3 QFo.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem Ygye input ctxt s0 k lower s u bs ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(YkW "frame_start")Yce u prepared s ->w2n bs<=scratchStart ->YbY s bs ws item ->YbY u bs ws item/\ (forall lo hi,YGF s ws bs lo hi ->YGF u ws bs lo hi) /\ YXz start s u bs.
Proof.
intros D start Prior Saved Site Time Path Fence Cache.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct(Ybdc start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd80 input ctxt s0 k lower en D Prior Saved At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMz en s(YJ _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfM _ _ _ _ _ Path)as(last&Run&Data).
destruct(YV0 s last rec(YJ _ _ C _ _ Site)Key Run)as(G&Keep).
pose proof(f_equal fst Data:memory last=memory u)as Mem.
pose proof(f_equal snd Data:globals last=globals u)as Globals.
pose proof(YPy _ _ _ _ _ Path _ _(reached_root prepared s))as Visit.
assert(Ws:FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by(now rewrite<-Globals,G).
assert(Words:forall a,w2n a+8<=w2n bs ->memory u a=memory s a).
{ intros a Bound;rewrite<-Mem;apply Keep.
intro Eq;subst a;rewrite Yo in Bound by lia;lia. }
split.
- exact(YzS s u bs bs ws item Cache(N.le_refl _) (YbJ _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit)Ws(fun a _=>Words a)).
- split.
+intros lo hi Forest;exact(Ycnm s u ws bs lo hi Forest Ws(fun a _=>Words a)).
+exact(Yd7C start s u bs(YbJ _ _ _ _ Visit)(reached_byte_order _ _ _ _ Visit)(fun a _=>Words a)).
Qed.
End Qbnz.
Module Qbo0.
Import Qat.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo Qaco QacR QacL QacK QacO QlZ Qaci Qhk QaC Qdi Qacg QbA Qau QbC QaT QNC Qa7 Qar Qa9 Qcc Qao Qbn QaK QZ Qai QQ QG QaW QJ QN QT Qac QY Qah Qaw Qae Qab Qan Qaa Q12 QbS Qbb.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma warm_address_table_above_prefix {F}(s:state 64 F)bs tx msg fence first owns tab:YaV s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->112<=w2n bs ->Yj s msg 152=panSem.Word tab ->w2n bs+80<=w2n tab.
Proof.
intros(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_)Prefix Low Slot.
set(row:=Build_record_table 152 20 24 4).
assert(Member:List.In row message_access_rows)by(now left).
destruct(Ybo _ _ _ _ _ Rows Member)as(pre&item&post&Where& ((_&Word) &_)).
change(Yj s msg 152=panSem.Word(Yq item))in Word.
rewrite Slot in Word;injection Word as E;subst tab.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Where;apply in_elt).
destruct(proj1 Group item In)as(Ready&Apart).
pose proof(proj1 Ready)as Base.
pose proof(Apart(n2w 88)(w2n bs+80-88)(Yq item)88 Prefix(or_introl(conj eq_refl eq_refl)))as Sep.
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
Theorem Ygyf input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=panSem.Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq gate child msg ->evaluate(YfI,gate)=(Some(panSem.Return rv),ended) ->forall a,YOp start bs a ->memory ended a=memory gate a.
Proof.
intros D start Sys Visit At Prior Saved Time Ev Cells Fr Link Group Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Visit At))as C.
rewrite Run in C;cbn[snd]in C;lia. }
pose proof Group as(h&old&fresh&warm&H&_&Max&BsFit&TxFit&Fence&Message&Header&_).
assert(Lo:112<=w2n bs)by(assert(112<=w2n YG)by(vm_compute;discriminate);lia).
assert(Room:forall a,YOp start bs a ->w2n a<scratchStart).
{ intros a A;pose proof(proj1(proj2 A));change(w2n h<=scratchStart)in Max;lia. }
assert(AwayMsg:forall a i,YOp start bs a ->i<176 ->a<>(msg+n2w i)%w).
{ intros a i A Small Eq;pose proof(proj1(proj2 A));apply(f_equal w2n)in Eq.
rewrite Yo in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(AwayFrame:forall a i,YOp start bs a ->i<=192 ->a<>(child+n2w i)%w).
{ intros a i A Small Eq;pose proof(Room a A);apply(f_equal w2n)in Eq.
rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->forall a,YOp start bs a ->memory ended a=memory u a).
{ intros u Site Ret a A.
exact(YTS start en u ended lower child msg rv a M(Yab _ _ _ D)Prior Saved Root Ev Cells Fr Link Site(Room a A) (AwayMsg a 112 A ltac:(lia))(AwayMsg a 120 A ltac:(lia))Ret Tm). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg Group Run)as[(_&Site&Ret)|(arm&key&stop&copied&last&Where&Rest&Frame&Key& (Al&Gap&Copy) &Gc&Next&Ret)].
- exact(Finish gate(reached_trans _ _ _ _ _ _ At Site)Ret).
- set(owns:=Yai base key stop).
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(WarmAfter:w2n bs+80<=w2n tab)by(exact(warm_address_table_above_prefix copied bs tx msg fence first owns tab Gc(or_introl Prefix)Lo Field)).
set(observe:=fun(b:word 64)len=>b=n2w 88/\len=w2n bs+80-88).
assert(Ranges:forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart).
{ intros b len(-> & ->);change(w2n(n2w 88:word 64))with 88.
change(w2n h<=scratchStart)in Max;repeat split;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
destruct(Yd6o copied last child tab key bs tx msg fence first owns observe Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Ranges Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd7w input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Visit Site Prior Saved Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&_&_&CodeKeep).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
intros a A;rewrite(Finish arm(reached_trans _ _ _ _ _ _ At Next)Ret a A).
change(memory(Yl arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(StoresKeep:memory z a=memory post a).
{ refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Link _ _ post _ z Post eq_refl Done Logic.I).
- intros i I;apply(AwayMsg a i A);cbn[List.In]in I;lia.
- intros i I;apply(AwayFrame a i A I). }
assert(Cell:YA(n2w 88)(w2n bs+80-88)a).
{ unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd78 _ _ _ A);pose proof(proj1(proj2 A));lia. }
rewrite StoresKeep,(CodeKeep a A),(WarmKeep _ _ a(conj eq_refl eq_refl)Cell).
destruct Copy as(Before&_&Keep).
unfold Yn in Before,H;rewrite H in Before;injection Before as<-.
apply Keep;left;pose proof(proj1(proj2 A));lia.
Qed.
End Qbo0.
Module Qbo1.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo Qbo0 Q5R QZf Q7l QNP QDf QNC Qoo Qhk QkV Qkk QlZ QaC QZ QaK Qcc Qao Qa9 QbA Qar Qa7 Qai Qag QQ QG QJ Qaf QN QT Qac QY Qah Qau Qab Qan QU Qo4 QEj Qcl Qaa Qct.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem Ygyg input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->forall a,YOp start bs a ->memory ended a=memory en a.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some( [(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)At Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact Group).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned.
destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell).
exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd7b input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Visit AtEx Prior Saved Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word&Earlier).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split.
- rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Ygyf input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Visit Gate Prior Saved Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as Keep.
intros a Old;change(memory(Yl ended)a=memory en a);rewrite Final,Exit,Z.
change(memory z a=memory en a);rewrite(Keep a Old).
change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Earlier a Old).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq.
Qed.
End Qbo1.
Module Qbo2.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb0 Qcx QEK QxD QaI Qaj Qdj Qhk Qfx QmW QlZ QDf QaC Qbs Qfp Qab Qbj QQ QJ QN QT QY Qac Qae Qao QZ Qbn QaK QkV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ygyh {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log builder fence first ws item:mapped s ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yht s msg te ->Ygk s msg bs ->Ydq s child msg ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->YbY s bs ws item ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YCV false s s t(ValWord child) \/exists raised dispatch ended finish rv,reached YaA s YaL dispatch/\ evaluate(YaL,dispatch)=(YdK raised rv,ended) /\ (YCV raised s finish t(ValWord child) /\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\ Yl finish=Yl ended/\ YbY dispatch bs ws item/\ Yc7 dispatch bs pl rows n bo arr tx log builder msg fence first/\ Ygk dispatch msg bs/\Ydq dispatch child msg/\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\ Yao dispatch child 112 msg/\ exists depth,reached YaA s preparation s/\ reached preparation s Ya0 depth/\Yx depth=Yx s/\ reached Ya0 depth YaL dispatch/\ Yx dispatch=Yx s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Run.
destruct(Yd7e s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)].
{ left;exact Skip. }
right.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yht depth msg te)by(unfold Yht,Yj in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Record);[lia|reflexivity]).
destruct(YRl raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(reached_trans _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
assert(Ready:YbY dispatch bs ws item)by(exact(YdsJ s dispatch bs ws item D Byte Data G Cache)).
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yn;rewrite G;exact Ptr.
- intros;now rewrite Data. }
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact(YDl s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)|]].
split;[unfold Ygk,Yj in*;now rewrite Data|split].
- unfold Ydq,Yj in*;now rewrite G,Data.
- split;[now rewrite G|].
split.
+change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold Yx;now rewrite Data,G.
Qed.
End Qbo2.
Module Qbo3.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qbo1 QFo Qbo2 Qbnt QRa Qb0 Qcx QnX QEK QZ2 QAL QaI Qhk Qkk Qfx QmW QlZ QDf QaC Qag Qav Qa9 Qai Qfp Qab Qbj QQ QG QJ QN QT QY Qah Qaw Qaa Qao QZ Qbn Qac Qcc Qan.
Open Scope N_scope.
Import QaX3 Qbnt.
Local Opaque evaluate.
Local Transparent Yi.
Local Example preparation_dispatch_keeps_ws:keeps_key(strlit "ws")Ynm YaL=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygyi input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log builder msg te fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->lower<=clock t ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yht s msg te ->Ygk s msg bs ->Ydq s child msg ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ya5 start ws ->YbY s bs ws item ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) -> (evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\ exists finish,YCV true s finish t(ValWord child)) \/exists post,reached YaA s prepared post/\ evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\ YbY post bs ws item/\ (forall lo hi,YGF s ws bs lo hi ->YGF post ws bs lo hi) /\ YXz start s post bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Workspace Cache Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->YbY finish bs ws item -> (forall lo hi,YGF s ws bs lo hi ->YGF finish ws bs lo hi) ->YXz start s finish bs ->Yd6H false s finish t(ValWord child) ->exists post,reached YaA s prepared post/\ evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\YbY post bs ws item/\ (forall lo hi,YGF s ws bs lo hi ->YGF post ws bs lo hi) /\ YXz start s post bs).
{ intros finish Domain Byte Own Preserve Older(post&At&Eq&Ret).
exists post;split;[exact At|split;[exact Ret|split]].
- apply(YdsJ finish post bs ws item);[| |exact(f_equal fst Eq)|exact(f_equal snd Eq)|exact Own].
+rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
+rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
- split.
+intros lo hi Forest.
apply(Ycnm finish post ws bs lo hi(Preserve lo hi Forest)).
*rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
*intros a Low High;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity.
+refine(Yd7A start s finish post bs Older _).
apply(Yd7C start finish post bs).
*rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms);reflexivity.
*rewrite(reached_byte_order _ _ _ _ At),Byte;reflexivity.
*intros a _ _;exact(f_equal(fun x=>fst x a)Eq). }
destruct(Ygyh s t child msg te bs pl rows n bo arr tx log builder fence first ws item Ms Layout Link Empty Input Warm Group Cache Run)as[Skip|(raised&dispatch&ended&finish&rv&Path&Eval& (Exit&Outcome) &Data&Cached&Active&Args&Handle&Ev&Slot&depth&Prep&ToDepth&Prefix&At&DispatchData)].
- right;exact(Ready s eq_refl eq_refl Cache(fun _ _ F=>F) (Yd7B start s s bs eq_refl)Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:Yd4 child).
{ apply Ylw;rewrite<-(proj2 Md);apply(Ycm dispatch child _ Md Record); [lia|reflexivity|lia|reflexivity]. }
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:YgA dispatch(child+n2w 168)%w).
{ apply(YuR start s depth dispatch lower child _ M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout ToDepth Prefix At).
rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
pose proof(Ygyg input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Site Prior Saved Time Cells Record Slot Handle Args Active Order Floor Ord Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 decoder_keeps_ws) (YaL,dispatch) (proj1 Md)preparation_dispatch_keeps_ws _ _ Eval)as Name.
assert(Words:forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory ended a=memory dispatch a).
{ intros a A Bound;apply Keep.
destruct Workspace as(Sponge&_&_& (nib&Startup&Room)).
split;[lia|split;[exact Bound|exists nib;split;[exact Startup|lia]]]. }
pose proof(YzS dispatch ended bs bs ws item Cached(N.le_refl _)Dom Byte Name Words)as End.
apply(Ready finish).
+exact(eq_trans(f_equal(@memaddrs _ _)Data) (eq_trans Dom(eq_trans(proj2 Md)(eq_sym(proj2 Ms))))).
+exact(eq_trans(f_equal(@be _ _)Data)(eq_trans Byte(reached_byte_order _ _ _ _ Path))).
+exact(YgyR ended finish bs ws item Data End).
+intros lo hi Forest.
apply(YgyS ended finish ws bs lo hi Data).
refine(Ycnm dispatch ended ws bs lo hi _ Name Words).
apply(Ycnm s dispatch ws bs lo hi Forest).
*rewrite(f_equal snd DispatchData:globals dispatch=globals s);reflexivity.
*intros a Low High;rewrite(f_equal fst DispatchData:memory dispatch=memory s);reflexivity.
+assert(PrefixFrame:YXz start s dispatch bs).
{ split;[rewrite(proj2 Md),(proj2 Ms);reflexivity|split;[exact(reached_byte_order _ _ _ _ Path)|]].
intros a _;exact(f_equal(fun x=>fst x a)DispatchData). }
refine(Yd7A start s dispatch finish bs PrefixFrame _).
refine(Yd7A start dispatch ended finish bs _(Yd7B start ended finish bs Data)).
exact(conj Dom(conj Byte Keep)).
+exact Exit.
Qed.
End Qbo3.
Module Qbo4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhb Qbny QdT Qb2 QT Qag Qdz Qa8 QaoF QEK QaN QaI Qai Qbnz Qbo3 QaX3 Qaf QJ QaW Qb0 Qab Qcf Qfp QY QN QG QuJ QFo Qcx.
Open Scope N_scope.
Local Opaque evaluate.
Local Example child_tail_keeps_bs:keeps_key(strlit "bs")Ydu YaA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygyj input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaO beacon/\ reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yl first=Yl beacon/\ (first=sys \/Y2N Yk3 beacon Yoh first sys) /\ Y9X lo hi/\Ya5 start ws/\ forall selected,reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yl selected=Yl beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists after last child,reached(Yh guestFn_process_unchecked_system_transaction)selected YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) /\ ((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\ exists finish,YCV true after finish last(ValWord child)) \/exists launch launched item,reached YaA after Yce launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\ hi<=w2n ws/\w2n bs<=scratchStart/\lower<=clock launch/\ FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\ YbY launch bs ws item/\YGF launch ws bs lo hi/\ Ych launch ws bs).
Proof.
intros D start Site Cut Prior Saved.
destruct(Ygyd input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&ws&bs&lo&hi&Beacon&First&Frame&Choice&SourceLow&Workspaces&Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)as(en&after&last&child&msg&te&tx&log&builder&pl&rows&n&bo&arr&item&fence&head&Entry&At&Ret&Child&Msg&Layout&Packet&Link&Empty&Group&Inputs&Warm&Order&Floor&Cache&Forest&Placed).
pose proof(reached_trans _ _ _ _ _ _ Entry At)as Tail.
pose proof(YaP _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(Ygyi input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)as[Fail|(post&Prepared&Finishes&Cached&Protect&OlderPrep)].
- now left.
- right.
destruct(Yg9 _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)as(launch&launched&Path&Launch&_&RunLaunch).
assert(ReachPost:reached QG.entry_call start prepared post)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp&Heap&Fit&Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(Ygye input ctxt s0 k lower post launch bs ws item D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache&Keeps&OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Reach Tail))child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
exact(Ygyc start after launch ws bs item Workspaces Cache Placed(Yd7A start after post launch bs OlderPrep OlderLaunch)).
Qed.
End Qbo4.
Module Qbo5.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qf0 Qee Qaa Qao Qfx QaC Qa2 QaG QbK QbL Qhj QXv Qhz QRa Qcx QQ QG Qcf QaN QY Qai QaI QN QT Qac QJ Qab Qah QaX3 Qbnt QFo.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Example exception_keeps_ws:forallb(fun k=>call_global_check k(preserves_key k 5)Ynl)[strlit "ws"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygyk {F}(s t:state 64 F)child rec ret bs ws item:mapped s ->empty_word s ->YE s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yko s child ->w2n bs<=scratchStart ->YbY s bs ws item ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YbY t bs ws item/\ (forall lo hi,YGF s ws bs lo hi ->YGF t ws bs lo hi) /\ (forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros Map Empty Active Cur Frame Floor Gap Quiet Bound Cache Run.
destruct(Yd8M s t child rec ret[strlit "ws"]exception_keeps_ws Map Empty Active Cur Frame Gap Quiet Run)as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Words:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Older;apply Keep.
pose proof Frame as(_&Top&_);change(w2n child+280<=2965299200)in Top.
split.
- intros i In Eq.
assert(i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Older by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yo in Older by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- exact(YzS s t bs bs ws item Cache(N.le_refl _)Domain Byte(Keys _(or_introl eq_refl)) (fun a _=>Words a)).
- split;[|exact Words].
intros lo hi Forest;exact(Ycnm s t ws bs lo hi Forest(Keys _(or_introl eq_refl))(fun a _=>Words a)).
Qed.
Theorem Ygyl input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YE s child ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yko s child ->w2n bs<=scratchStart ->YbY s bs ws item ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Yce s(Yh guestFn_frame_start)en/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Yce s driver head/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\ Yc7 head bs pl rows n bo arr tx log builder msg fence first/\ YbY head bs ws item/\ (forall lo hi,YGF s ws bs lo hi ->YGF head ws bs lo hi) /\ YXz start s head bs.
Proof.
intros D start Prior Saved Site Time Active Tables Quiet Bound Cache Run.
destruct(Yd8P input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first D Prior Saved Site Time Active Tables Run)as(en&mid&rv&head&last&out&Entry&Start&Body&Driver&Head&Drive&End&Live).
destruct(YYg input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Frame&Cur&Floor&Gap).
assert(Map:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ _ D)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Entry)as At.
assert(Empty:empty_word en).
{ exact(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YE en child)by(unfold YE;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:Yko en child)by(change(Yko(Yl en)child);now rewrite Start).
destruct(Ygyk en mid child rec rv bs ws item(path_mapped _ _ _ _ Map At)Empty Ev Rec Frame Floor Gap Q Bound(YgyR s en bs ws item Start Cache)Body)as(Cached&Preserve&Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|split;[exact Drive|split;[exact End|split;[exact(Live Quiet)|]]]]]].
split;[exact(YgyR mid head bs ws item Head Cached)|].
split.
- intros lo hi Forest.
apply(YgyS mid head ws bs lo hi Head),Preserve.
exact(YgyS s en ws bs lo hi Start Forest).
- destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
refine(Yd7A start s en head bs(Yd7B start s en bs Start)_).
exact(Yd7A start en mid head bs(Yd7C start en mid bs Domain Byte(fun a _=>Words a)) (Yd7B start mid head bs Head)).
Qed.
End Qbo5.
Module Qbo6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q1u QIH QXw Qc7 Qav Qcf Qbo5 Qbg QaX3 QG QJ Qaf QY Qai QaC Qcx QaI Qab QN QT Qee QaG QFo.
Open Scope N_scope.
Local Definition Ygym f:=outside_driver f||bool_decide(f=strlit "run_frames").
Local Example system_launch_site_is_unique:forallb(YaG Yb5y Ygym)(functions guestAst)=true/\ forallb(YaG(fun q=>negb(separated Yb5y Ygym q)) (outside_names YB6))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated Yb5y Ygym q)) (outside_names YB6)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygyn {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yce s ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yce t ->s=t.
Proof.
destruct system_launch_site_is_unique as(A&B&C).
exact(Ydf9 Ygym Yb5y Yce sys s t A B C eq_refl).
Qed.
Theorem Ygyo input ctxt s0 k sys original launch launched lower child bs pl rows n bo arr tx log builder msg fence first ws item lo hi:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yce original ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yce launch ->lower<=clock original ->evaluate(Yce,original)=(Some(panSem.Return(ValWord child)),launched) ->YbY original bs ws item ->YGF original ws bs lo hi ->YE launch child ->Yc7 launch bs pl rows n bo arr tx log builder msg fence first ->Yko launch child ->w2n bs<=scratchStart ->exists head last out,reached Yce launch driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\ Yl launched=Yl last/\ Yc7 head bs pl rows n bo arr tx log builder msg fence first/\ YbY head bs ws item/\YGF head ws bs lo hi/\ YXz start launch head bs.
Proof.
intros D start Prior Saved Sys Original At Time Run Cache Forest Active Tables Quiet Bound.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ _ _ D). }
pose proof(Ygyn sys original launch(YJ _ _ C _ _ Sys)Original At)as Same.
subst original.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Visit.
destruct(Ygyl input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log builder msg fence first ws item D Prior Saved Visit Time Active Tables Quiet Bound Cache Run)as(en&mid&rv&head&last&out&_&_&Reach&Driver&Frame&Group&Cached&Protect&Older).
exists head,last,out;exact(conj Reach(conj Driver(conj Frame(conj Group(conj Cached(conj(Protect lo hi Forest)Older)))))).
Qed.
End Qbo6.
Module Qbo7.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qfp QJ QbG QN QT QhK QXw Qav Qbo QaI.
Lemma Yrf {F}(s:state 64 F):reached YaA s preparation s.
Proof.
change(reached(Seq Skip(Seq preparation prepared))s preparation s).
eapply reached_child;[|apply seq_left_run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.
Example preparation_excludes_prepared:excludes_site YbMy Y3Q preparation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygyp {F}(en post:state 64 F):code en=Yi ->reached YaA en prepared post ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros C At;destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(q&u&Step&Rest)];[discriminate Bad|].
change(child_run(Seq panLang.Skip(Seq preparation prepared))en q u)in Step;destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &Skip)].
{ destruct(Ya4 _ _ _ _ Rest)as[(Bad&_)|(q&u&Bad&_)];[discriminate Bad|inversion Bad]. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya4 _ _ _ _ Rest)as[(Bad&_)|(q&u&Edge&Fin)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)];[|now exists u].
pose proof(YaS YbMy Y3Q(proj1 prepared_unique_tables)preparation en prepared post C preparation_excludes_prepared Fin)as Bad;discriminate Bad.
Qed.
End Qbo7.
Module Qbo8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qhb Qbo4 Qbny Qb2 QaX4 QT QbS QaG QaoF Qbo6 QaI Qai Qee Q67 Qaf Qbo7 QJ QaW Qb0 Qab QaS Qdi Qcf Qfp QY QN QG Qk4 Q1u QXw Qcx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Ygyq input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body first ->Yl first=Yl b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after prepared post ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Yce launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YE launch child ->Yko launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->exists ws lo hi item,Y9X lo hi/\Ya5 start ws/\ lower<=clock head/\w2n bs<=scratchStart/\ YbY head bs ws item/\Ysd head ws bs lo hi/\ Ych head ws bs.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YJ _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Ygyj input ctxt s0 k first lower D Sys Early Prior Saved)as(beacon&entry&ws&block&lo&hi&Visit&Site&InitFrame&Choice&Base&Workspace&FromEntry).
pose proof(Yfl start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other&tailfin&frame&Other&Tail&Cases).
assert(other=after).
{ apply(YOO first other after Cfirst).
- exact(reached_trans _ _ _ _ _ _ Other(Yrf other)).
- exact(reached_trans _ _ _ _ _ _ At(Yrf after)). }
subst other.
destruct Cases as[(Raised&finish&Exit)|(original&launched&item&Orig&Returns&End&Limit&Before&Bs&Cache&Forest&Placed)].
{ destruct(Ygyp after post(YJ _ _ Cfirst _ _ At)Prepared)as(mid&Normal).
congruence. }
pose proof(reached_trans _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(reached_trans _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(Ygyn first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp&old&fresh&warm&Ptr&Align&Fit&BsBefore&TxBefore&Fence&Msg&Arr&Slot&_).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:Yc7 launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(YBW launch bs tx msg fence tab _(YS bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W)Own). }
assert(PriorPlus:YC QG.entry_call start(lower+1))by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(Ygyo input ctxt s0 k first launch launch launched_child lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt Before RunLaunch Cache Forest Child Active Quiet Limit)as(driver_entry&final&value&DriverAt&Exec&Same&Tables&Cached&Protected&Older).
assert(driver_entry=head).
{ apply(YXt first driver_entry head Cfirst).
- exact(reached_trans _ _ _ _ _ _ LaunchAt DriverAt).
- exact(reached_trans _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h&ls&fs&ws' &Heap&_&Max&Block&Tx&Gap&Message&Table&Key&_).
assert(Alloc:YaK(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
pose proof(Ygyc start launch head ws bs item Workspace Cache Placed Older)as AtHead.
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit(conj Cached(conj(conj Key(conj Alloc(conj Protected End)))AtHead)))))).
Qed.
End Qbo8.
Module QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qbd QpU QaQ QN Qae.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import panLang.
Import finite_map alist.
Import extra.
Import asm.
Import Base.
Import panSem.
Import panProps.
Import list.
Import pan_commonProps.
Import lemmas.
Import alignment.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import Permutation.
  Lemma YH8 {F}(t:state 64 F)bs tx msg fence first(owns X Y:word 64->N->Prop):YZ t bs tx msg fence first(fun p k=>owns p k \/X p k) ->YZ t bs tx msg fence first Y ->YZ t bs tx msg fence first(fun p k=>owns p k \/(X p k \/Y p k)).
Proof.
intros(hq&old2&fresh2&warm2&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl2&Tr2&Wa2&G2&ND&Bounds) (hp&old&fresh&warm&P&_&_&_&_&_&_&_&_&_&BlT&TrT&WaT&GT&_&Fit).
assert(Eo:old2=old).
{ apply(YhR t hq hp bs _ _ _ Bl2 BlT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(YhR t hq hp tx _ _ _ Tr2 TrT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(YhR t hq hp msg _ _ _ Wa2 WaT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
exists hq,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G2)]|split;[exact ND|]].
- intros r I;destruct(proj1 G2 r I)as(R&Ap);split;[exact R|].
intros b len c k[O|[S|Z]]J.
+exact(Ap b len c k(or_introl O)J).
+exact(Ap b len c k(or_intror S)J).
+exact(proj2(proj1 GT r I)b len c k Z J).
- intros b len[O|[S|Z]];[exact(Bounds b len(or_introl O))|exact(Bounds b len(or_intror S))|].
unfold Yn in H,P;rewrite H in P;injection P as<-;exact(Fit b len Z).
Qed.
Lemma Yet {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):YZ s bs tx msg fence first X -> (forall p k,owns p k ->X p k) ->YZ s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds)Sub.
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(Sub b k O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P;exact(Ap b k c l(Sub b k O)P)].
Qed.
End QeY.
Module Qbo9.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbM QyE QbOJ QT Qb7Z QU Qb3X QQ QdZ QN Qar Qau QauH Qae Qa7 QayL Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem Ygyr {F}(s t:state 64 F)hp ws item owns key value ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->YbY s hp ws item ->Yau owns item -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yca 32(YeLx ws owns)key ->Ya s(strlit "t")(Yq item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop arrays,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws(YdN item arrays) /\Yau owns(YdN item arrays) /\ (YdN item arrays=item \/w2n hp<=w2n(array_keys arrays)) /\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low C Away Bounds Query T K V Run.
destruct(YeLy s t hp ws item owns key value ret M H A Limit Low C Away Bounds Query T K V Run)as(stop&arrays&Ptr&Align&Span&Final&Sep&Keep).
exists stop,arrays;refine(conj Ptr(conj Align(conj Span(conj Final(conj Sep(conj _ Keep)))))).
destruct C as(_&_&Width&Older&Ready).
destruct Final as(_&_&_&_&New).
refine(Ye9K s t hp stop item(YdN item arrays)(YeLx ws owns)key value ret Ready New eq_refl _ _ _ _ H A Limit M T K V Run).
- intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Ydn s hp item _ _ Ready Seg));lia.
- intros b len[(-> & ->)|Own];[|exact(Bounds b len Own)].
pose proof(proj2(Ydn s hp item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
unfold sourceBase in Low;lia.
- rewrite Width;exact(proj2 Query).
- rewrite Width;exact(proj1 Query).
Qed.
Lemma Ygys {F}(s t:state 64 F)hp top pl bs msg(X:word 64->N->Prop)item q:Yn s hp ->Yn t top ->w2n msg+176<=w2n hp ->YaC t top q ->Yq q=Yq item -> (q=item \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->Yk9 pl bs msg item ->(forall b len,YdI msg item b len ->X b len) ->Yk9 pl bs msg q/\forall b len,YdI msg q b len ->Yg0 s t X b len.
Proof.
intros H P M Ready Addr Shift Loc Old.
split.
- intros b len J;destruct(Yeme t hp top item q b len Ready Addr Shift J)as[Was|New];[exact(Loc b len Was)|right;lia].
- intros b len(J&L);destruct(Yeme t hp top item q b len Ready Addr Shift J)as[Was|New].
+left;exact(Old b len(conj Was L)).
+right;destruct Ready as(Base&_&Wide&Live).
destruct(YhH t top _ _ _ _ Live Base Wide b len J)as(A&B&C).
split;[exact A|split;[exact B|split;intros h Ph;unfold Yn in*;[rewrite H in Ph|rewrite P in Ph];now injection Ph as<-]].
Qed.
End Qbo9.
Module QboA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import alignment.
Import QaD Qbo9 Qp6 QT QU QiQ FirstDirectRows QQ QdZ QIS QbFE Qaj Qanb QN Qau Qae Qa7 Qas QayH QayL Qad Qcx QbTX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Ygyt {F}(e t:state 64 F)root hp fp sp ws item owns v:mapped e ->Ya e(strlit "root")root ->YbY e hp ws item ->YaH e hp fp sp ->YbA hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yca 32(YeLx ws owns)root ->evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->exists top next,Yn t top/\w2n hp<=w2n top<=w2n Yy/\YbY t top ws next/\ Yq next=Yq item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdLb _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yq item))e)in*.
destruct(Ydqd _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(FirstDirectRows.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yx n1=Yx e)by(unfold n1,Yx;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Ygj(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1&_&Bu1&_).
subst t u;exists hp,item.
assert(G:globals u1=globals e)by exact(f_equal snd(eq_trans Du Mn1)).
split;[unfold Yn;cbn;rewrite G;exact(proj1 P)|split;[lia|split;[|auto]]].
apply(cache_transfer e _ hp ws item);[unfold Yx in*;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Cache].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(Ydqd _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(Yds n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaH e2 hp fp sp)by(unfold YaH in*;rewrite Ge2;exact P).
assert(Cache2:YbY e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeLj e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
destruct(YfY1 e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' &Pstop' &Al&_).
assert(Es:stop'=stop)by(unfold Yn in*;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(YI _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaE _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(Yds n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)as(ot&Eb3&Eot&Hot);subst b3.
destruct(Yds n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)as(ok&_&Eok&Hok).
destruct(Yds n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yq item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as<-;injection Eok as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:YbY e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:Yn e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop)by(intros b len Ob;destruct(Bound b len Ob)as(X1&X2&X3);repeat split;lia).
destruct(Ygyr e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)as(stop3&arrays&P3' &Al3&Span3&CacheZ&ApZ&Origin&KeepZ).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Ygj(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YI _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1&_&Br1&_).
subst t u last u3.
exists stop3,(YdN item arrays).
assert(G:globals last2=globals z3)by exact(f_equal snd Dr).
split;[unfold Yn;cbn;rewrite G;exact P3'|split;[lia|split]].
+apply(cache_transfer z3 _ stop3 ws(YdN item arrays));[unfold Yx in*;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|exact CacheZ].
+split;[reflexivity|destruct Origin as[E0|L];[now left|right;change(w2n hp<=w2n(array_keys arrays));lia]].
Qed.
End QboA.
Module QboB.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbM Qct QbTe QbOK Qhb QbTj QyE Qbo9 QboA QbNA QbOJ QbTi QbTZ QbTd QbTI QbTc QbTY QaX4 QT Qb7Z QU Qaw Qan Qah Qb3X Qm0 Qcm QQ Qac Qai Qcj QdZ QbTW QaX2 Q6B QJ Qb0 Qab Qanb QY QN Qar Qau QG Qar6 QayN Qb3p QbID Qae Qa7 Qas QayL Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygyu {F}(e t:state 64 F)root hp fp sp ws item(owns:word 64->N->Prop)v:mapped e ->Ya e(strlit "root")root ->YbY e hp ws item ->YaH e hp fp sp ->YbA hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->88<=w2n root ->w2n root+32<=w2n ws ->evaluate(YwA,e)=(Some(panSem.Return v),t) ->exists top next,Yn t top/\w2n hp<=w2n top<=w2n Yy/\YbY t top ws next/\ Yq next=Yq item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros M R C A O Lim Low Sep Bounds L U Run.
set(X:=fun(b:word 64)len=>owns b len \/ (b=n2w 88/\len=w2n ws+40-88)).
pose proof C as(_&_&_&Before&Ready).
assert(Apart:Yau X item).
{ intros b len c k[I|(-> & ->)]Sg;[exact(Sep b len c k I Sg)|].
left;pose proof(proj1(Ydn e hp item c k Ready Sg));change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[I|(-> & ->)];[exact(Bounds b len I)|].
pose proof(proj2(Ydn e hp item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
  assert(Query:Yca 32(YeLx ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j&J& ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;right;split;reflexivity|].
unfold YA;rewrite(Yov root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
exact(Ygyt e t root hp fp sp ws item X v M R C A O Lim Low Apart Valid Query Run).
Qed.
Theorem Ygyv input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YyL s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbA hp fp sp ->Yb5 s Yc2 Yc1 YG ->Y54 s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->evaluate(YyL,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yq next=Yq item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgEU s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(Yeo4 input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yxv s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgG2 _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yl t)h);rewrite Done;exact Hz|exact(conj(Yxv z t h ws item Done Cz)(conj eq_refl(or_introl eq_refl)))].
- assert(Ae:Y7 e).
{ refine(Yld Yfex start e YwA lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yab _ _ _ D)U P _(reached_trans _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(YgG2 _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Ydn s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yn e h)by(change(Yn(Yl e)h);rewrite Entry;exact Hz).
destruct Ae as(h0&f&p&Ar&Ord).
assert(h0=h)by(unfold Yn in He;unfold YaH in Ar;rewrite He in Ar;destruct Ar as[P0 _];now injection P0);subst h0.
pose proof(YgFv s hp ws nib lo hi Ms(proj1 A) (proj1(proj2 O))Layout Forest(proj1 Work)Nib Room)as Leaf.
destruct(YgG0 s e hp fp sp lo hi ws empty code_hash Ms A O ltac:(lia)Default Hash Leaf Lo Hi EL EH Into)as(rootKey&R&L&U0).
assert(Low:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
destruct(Ygyu e y rootKey h f p ws item(fun _ _=>False)out(path_mapped _ _ _ _ Ms Into)R(Yxv z e h ws item Entry Cz)Ar Ord(proj1(proj2 Ord))Low ltac:(intros b len d size I;contradiction)ltac:(intros b len I;contradiction)L U0 Call)as(top&next&Hy&Grow&Cy&Addr&Shift).
assert(Hu:Yn u top)by(change(Yn(Yl u)top);rewrite Next;exact Hy).
destruct(YgG8 input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(Yxv y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgG2 _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yl t)fin);rewrite Exit;exact Hf|refine(conj(Yxv last t fin ws next Exit Cf)(conj Addr _))].
destruct Shift as[Eq|Above];[now left|right;lia].
Qed.
Theorem Ygyw input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->Yn s hp ->YbY s hp ws item ->YgGA s ws ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\Yq next=Yq item/\(next=item \/w2n hp<=w2n(array_keys(table_arrays_at next))).
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaH in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(Yj3 input ctxt s0 k sys Ycs s D Sys At)as Eq.
destruct(Ydqd _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YyL,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycs s YyL e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgG2 _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y54 e ws lo hi).
{ apply(Ycnl s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(Ygyv input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(Yxv s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yl t)top);rewrite Frame;exact Ptr|exact(conj(Yxv z t top ws next Frame Ready)Away)].
Qed.
Theorem Ygyx input ctxt s0 k sys s t lower hp ws item ret pl bs msg(X:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->Yn s hp ->YbY s hp ws item ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n hp<=w2n Yy ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->Ych s ws bs ->Yk9 pl bs msg item -> (forall b len,YdI msg item b len ->X b len) ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ych t ws bs/\ exists top next,Yn t top/\YbY t top ws next/\ Yk9 pl bs msg next/\cache_carry hp item next/\ forall b len,YdI msg next b len ->Yg0 s t X b len.
Proof.
intros D start main Sys At U P Work H Ready Bs Limit PW BM Fit Placed Loc Old Run Time.
pose proof Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
assert(Block:QaX4.Ysd s ws bs beg last).
{ refine(Yfxp s s ws bs beg last bound kinds live child Graph Bs _(proj1 Ready) (fun _ _=>eq_refl)).
exists hp;split;[exact H|lia]. }
pose proof(YgGJ input ctxt s0 k sys s lower ws bs beg last D Sys At U P Work(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run))Min Block)as Reader.
split.
- exact(proj1(YgGC input ctxt s0 k sys s t lower hp ws item(fun _ _=>False)ret pl bs msg D Sys At U P Work H Ready Limit PW BM Fit Placed Loc Reader ltac:(intros b len d size I;contradiction)ltac:(intros b len I;contradiction)Run Time)).
- destruct(Ygyw input ctxt s0 k sys s t lower hp ws item ret D Sys At U P Work H Ready Reader Run Time)as(top&next&Ptr&New&Addr&Shift).
pose proof New as(_&_&_&_&Live).
destruct(Ygys s t hp top pl bs msg X item next H Ptr Fit Live Addr Shift Loc Old)as(L&Keep).
exists top,next;refine(conj Ptr(conj New(conj L(conj _ Keep)))).
intros Y Away Bounds b len c w J Seg.
destruct(Yeme t hp top item next c w Live Addr Shift Seg)as[Was|After].
+exact(Away b len c w J Was).
+left;pose proof(Bounds b len J);lia.
Qed.
End QboB.
Module QboC.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdr QrE Qbk QbW Qeo QeJ QZ QtO QqH Qcv QCB Qk3 Qas3 Qar Qau QwL QAj Qb7V Qb7j Qb7T Qb7U Qae QbA Qcy.
Open Scope N_scope.
Import panLang.
  Definition Ygyy {F}(en:state 64 F)hp(bs:word 64)buf dir packet X r ix item:Prop:=exists origin registry R ks ns ord half parts records zones,let kept:=YexV en hp dir registry R ks ns ord half parts records zones in Yfi X origin en hp registry R packet/\Ylr registry R records zones/\ YcV en hp dir parts records zones/\sourceBase<=w2n dir/\ accounts_at en hp dir(Yvi registry R X)(YFN registry)ks ns ord half/\ (forall b len,YV ix b len ->YcI parts records zones b len) /\ Yau kept r/\Yau kept item/\ forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b/\YU b len buf 64.
Definition Ygyz {F}(en:state 64 F)hp(bs:word 64)buf dir packet X r item:Prop:=forall ix,FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq ix)) ->YaC en hp ix ->Ygyy en hp bs buf dir packet X r ix item.
Definition Ygz0 {F}(en:state 64 F)(bs:word 64)dir packet X item hp parts records zones:=Yms X en dir packet hp parts records zones/\ forall p k,YV item p k ->w2n p+k<=w2n bs \/ (X p k/\YcI parts records zones p k).
Theorem Ygz1 {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X r item:YdW en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ygz0 en bs dir packet X item) ->Ydf en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->Yn en hp ->Ypj en hp bo bo bs r ->Ygyz en hp bs buf dir packet X r item.
Proof.
intros(Runtime&h&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& ((origin&registry&R&Group&Accounts&Private) &st&Named&SizeSt&ProtectedSt) &Safe) &IX) (_&Xbuf&Prefix&Index&_)Bound End BsLow Ptr(_& (_&Field) &_&_&_&Re&_)x Nx Rx.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(st=x)by(apply(Ya8 en hp hp st x(YaQ en hp st(proj1 ProtectedSt))(YaQ en hp x Rx));rewrite Nx in Named;now injection Named);subst st.
destruct Accounts as(_&Addr&AC);destruct(YKo en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo en bs _ _ YaJ B Member)as(xs&row&ys&Eq&Slot&W&Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:YwS dir records zones(w2n bs)).
{ destruct Floor as(D&Rec&Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:YcI parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).
pose proof(proj2 Slot)as V;change(Yj en bs 72=Word(Yq row))in V.
assert(row=r)by(apply(Ya8 en hp hp row r(YaQ en hp row RR)Re);congruence);subst r.
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj(proj2 ProtectedSt)_)))))).
assert(Low:forall b len,YexV en hp dir registry R ks ns ord half parts records zones b len ->w2n bs<=w2n b).
{ intros b len Kept;exact(Yexx X origin en hp dir registry R ks ns ord half parts records zones packet(w2n bs)(w2n arr+128-88)Group AT Dir Lo Prefix ltac:(lia)b len Kept). }
split.
- intros b len p size Kept Piece.
exact(Y6w X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- split.
+intros b len p size Kept Piece;destruct(Safe p size Piece)as[Early|(Xp&Prot)].
*right;specialize(Low b len Kept);lia.
*exact(Y6w X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir Xp Prot b len Kept).
+intros b len Kept;destruct(YexW X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L&Size&Last).
exact(conj L(conj Size(conj Last(conj(Low b len Kept)(Y6w X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept))))).
Qed.
End QboC.
Module QboD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import Qa0 Qbh QaT Qat Qbk QZ QfA QbW QaC.
Import SiteTracker.
Import Qb7n QZA Qa7 Qb8N.
Lemma Ygz2 {F}(s:state 64 F)bs tx msg os fs ws ix b len:List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YezD s bs tx msg b len -> (b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=Yq ix/\len=88) \/exists q,List.In q((os++fs)++ws) /\b=Yq q/\len=88/\Yj s bs 72<>Word b.
Proof.
intros B T W Name[Block|[Transaction|[Message|(p& -> & -> &Different& [Bound|Global])]]];try tauto.
- right;right;right;right;destruct Bound as(as0&ts&ms&Ba&Ta&Wa&J).
assert(Origin:exists q,List.In q((os++fs)++ws) /\Yq p=Yq q).
{ apply in_app_or in J as[J|J];[apply in_app_or in J as[J|J]|].
- destruct(Yey4 s s bs _ _ _ B Ba(fun _ _=>eq_refl)p J)as(q&I&E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yey4 s s tx _ _ _ T Ta(fun _ _=>eq_refl)p J)as(q&I&E);exists q;split;[apply in_or_app;left;apply in_or_app;auto|exact E].
- destruct(Yey4 s s msg _ _ _ W Wa(fun _ _=>eq_refl)p J)as(q&I&E);exists q;split;[apply in_or_app;right;exact I|exact E]. }
destruct Origin as(q&I&E);exists q;auto.
- right;right;right;left;rewrite Name in Global;injection Global as<-;auto.
Qed.
End QboD.
Module QboE.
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
Import Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QbOA.
End QboE.
Module QboF.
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
Import QeW Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
End QboF.
Module QboG.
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
Import QeW Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF QEo QAj QayY QayN.
End QboG.
Module QboH.
Import QaP.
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
Import QeW Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF QAj QayY QayN QboG QEo.
End QboH.
Module QboI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qas3 Qas4 Qaa Qau Qar QaK QZ Qa7 Qae QrW Qjc Qag QaYQ QkU QtC QcI QT QQ QU Qad.
Open Scope N_scope.
Import QXd QJe.
Theorem Ygz3 {F}(s t:state 64 F)hp bs bo out r key value ret:Ypj s hp bo out bs r ->YaR s hp r ->w2n bs+80<=w2n(Yq r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->YJ2 hp r key ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaR t stop q/\Ypj t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
destruct(YHv(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&Ptr&Grow).
destruct(Y0r s t _ M(ex_intro _ hp(conj H Al))Run Logic.I)as(h&P&A).
rewrite Ptr in P;injection P as<-.
pose proof(Yap(strlit "bs")_(proj2(proj2 fresh_call_visible)) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)as Name.
assert(Slot:Yao t bs 72(Yq r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj;rewrite<-Old;unfold Yj.
apply(Yk7 s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
unfold YoF,YU;repeat split;left;lia.
- unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YeIE s t hp r key value ret Linked H Al Limit Supported M T K V Run)as[Same|(ns&ord&high&End&_&New)].
- pose proof(Yrr t hp stop r(proj1 Grow)Same)as Live.
exists stop,r;split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[left;reflexivity|split;[exact Live|]]]]]].
exact(Ye4E s t hp stop bs bo out r r Row(proj1 Live)eq_refl eq_refl(proj1 Grow)Name Slot Bo Out(or_introl eq_refl)).
- unfold Yn in End,Ptr;rewrite Ptr in End;injection End as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact A|split;[exact Grow|split;[reflexivity|split;[right;exact(N.le_refl _)|split;[exact New|]]]]]].
exact(Ye4E s t hp stop bs bo out r _ Row(proj1 New)eq_refl eq_refl(proj1 Grow)Name Slot Bo Out(or_intror(N.le_refl _))).
Qed.
Import Qqa Qab QasK.
Theorem Ygz4 {F}(s t:state 64 F)hp bs bo out r key ret:Ypj s hp bo out bs r ->YaR s hp r ->w2n bs+80<=w2n(Yq r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->YJ2 hp r key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaR t stop q/\Ypj t stop bo out bs q.
Proof.
intros Row Linked Before Bo Out H Al Limit M Supported Key Run.
destruct(YpK s t bs(Yq r)ret(proj1 M) (proj1 Row) (proj1(proj2 Row))Run)as(en&fin&val&k&Entry&Exit&Name&T&K&V&SetRun).
unfold Ya in Name,Key;rewrite Key in Name;injection Name as<-.
pose proof(Y8w s en hp bo out bs r Entry Row)as RowEn.
pose proof(YiF s en hp r Entry Linked)as LinkEn.
change(Yn(Yl s)hp)in H;change(mapped(Yl s))in M;rewrite<-Entry in H,M.
destruct(Ygz3 en fin hp bs bo out r key(n2w 1)val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)as(stop&q&Ptr&A&Grow&Address&Place&New&Retained).
exists stop,q;split;[change(Yn(Yl t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];split;[exact(YiF fin t stop q Exit New)|exact(Y8w fin t stop bo out bs q Exit Retained)].
Qed.
End QboI.
Module QboJ.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import QI0 Q68 QaL Qau Qar Qa7 Qae Qaa QaK QXd Qbi.
Open Scope N_scope.
Theorem Ygz5 {F}(s:state 64 F)hp src dst key:Ybj s hp src ->Yiz s(Yq src)key ->Yav dst=Yav src ->Yau(YV src)dst ->YJ2 hp dst key.
Proof.
destruct src as[tab size lanes[ks ns ord half]].
intros R(i&count&keys&stride&order&leaf& (_&C) &I& (_&K) & (_&S) & (_&O) &Read& ->)Width Apart.
pose proof R as(_&_&_&_&Al&_&_&_&pos&next&live&slots&Lay&_&_&_&Nx&Live&Shape).
destruct Lay as((KR&NR&Fit) &Before&_&_&Small&_& (_&St) & (_&Ks) &_& (_&Pos) & (_&Ord)).
cbn[table_arrays_at array_keys array_order array_nodes Yq table_stride table_lanes Yav array_half Yc9]in*.
rewrite C in Pos;injection Pos as<-;rewrite K in Ks;injection Ks as Ek;subst keys;rewrite S in St;injection St as Es;subst stride;rewrite O in Ord;injection Ord as Eo;subst order.
destruct Shape as[(-> &_)|(_&root&tag&Index&_)].
{ change(w2n i<0)in I;lia. }
destruct Index as(_&_&_&_&_&_&_&_&Rows).
destruct(Rows i I)as(q&Sel&L);rewrite Read in Sel;injection Sel as<-.
pose proof(N.le_trans _ _ _(N.lt_le_incl _ _(proj2(Live leaf L)))(proj2 Nx))as Bound.
set(len:=(2*half+1)*(8*lanes)).
assert(Seg:YV(Build_table_instance tab size lanes(Build_table_arrays ks ns ord half))ks len)by(right;left;split;reflexivity).
assert(Roof:w2n ks+len<=w2n hp).
{ destruct R as(Base&_&Stride&Contents);exact(proj2(proj2(YcF s hp tab size _ _ Contents Base Stride ks len Seg))). }
assert(Space:w2n leaf*(8*lanes)+8*lanes<=len).
{ unfold len;rewrite<-N.mul_succ_l;apply N.mul_le_mono_r;change(w2n leaf<=2*half)in Bound;lia. }
assert(E:w2n(ks+leaf*n2w(8*lanes))%w=w2n ks+w2n leaf*(8*lanes)).
{ pose proof(w2n_lt hp).
rewrite<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,Yo;[reflexivity|lia]. }
apply(Yebs hp dst(ks+leaf*n2w(8*lanes))%w lanes).
- apply aligned_iff;change(w2n(ks+leaf*n2w(8*lanes))%w mod 8=0);rewrite E.
apply aligned_iff in Al;change(w2n ks mod 8=0)in Al.
rewrite N.add_mod by discriminate;rewrite Al;replace(w2n leaf*(8*lanes))with((w2n leaf*lanes)*8)by ring;rewrite N.mod_mul by discriminate;reflexivity.
- rewrite Width;exact Small.
- rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Roof;nia.
- intros b n p width(-> & ->)D;specialize(Apart ks len p width Seg D).
unfold YU in*;rewrite E;change(w2n leaf<=2*half)in Bound;unfold len in Apart;nia.
Qed.
Import Qay1 Qcv Qbk QaT QaQ QZ.
Import list.
Import pan_commonProps.
Theorem Ygz6 {F}(s:state 64 F)bs tx msg fence first hp owns outer key dst:YZ s bs tx msg fence first owns ->Yn s hp ->Yj s tx 32=Word outer ->Yiz s outer key ->Yao s bs 72(Yq dst) ->Ybj s hp dst ->YJ2 hp dst key.
Proof.
intros(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H Field Key(_&Block)Ready.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &Size&_)).
destruct(YEH _ _ _ 6%nat YaJ Bl eq_refl)as(r&Ar& ((_&R) &Width&_)).
change(Yj s tx 32=Word(Yq src))in Tx;rewrite Tx in Field;injection Field as<-.
change(Yj s bs 72=Word(Yq r))in R.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In r old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(Ya8 s hp hp r dst(proj1(proj1 Group r Read))Ready);congruence);subst r.
apply(Ygz5 s hp src dst key(proj1(proj1 Group src Member))Key).
- change(Yav src=20)in Size;change(Yav dst=20)in Width;congruence.
- apply(proj2 Group dst src Read Member);rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj(map Yq old)(map Yq fresh)Outer(Yq src));[rewrite<-E;now apply in_map|now apply in_map].
Qed.
Import string.
Import mlstring.
Import Ast.
Import QT QZ QaK.
End QboJ.
Module QboK.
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
Import lemmas.
Import Parameters.
Import alignment.
Import Qar QaK Qae Qaa Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaQ QaT QaK Qbk QaL Qcv QZ QbC QfA QaC.
Import SiteTracker.
Import Qb7n QZA Qa7 Qbi QbS Qat Qaa Qay1.
Theorem Ygz7 {F}(s:state 64 F)bs pl rows count bo arr tx log buf msg fence first packet stop hp r:let owns:=Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YZ s bs tx msg fence first owns ->Yn s hp ->88<=w2n bs ->w2n buf+64<=w2n tx ->Yao s bs 72(Yq r) ->Ybj s hp r ->exists outer,Yj s tx 32=Word(Yq outer) /\Yav outer=20/\Ybj s hp outer/\ (forall b len,YV outer b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,YV outer b len ->YU b len buf 64) /\Yau(YV outer)r.
Proof.
intros owns(h&old&fresh&warm&Ptr&A&Fit&Gap&Tlo&Floor&Msg&Bound&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)H Low Buf(_&Block)Ready.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &Size&_)).
destruct(YEH _ _ _ 6%nat YaJ Bl eq_refl)as(dst&Ar& ((_&Dst) &Width&_)).
change(Yj s tx 32=Word(Yq src))in Tx;change(Yj s bs 72=Word(Yq dst))in Dst.
assert(I:List.In src fresh)by(eapply List.nth_error_In;exact At).
assert(J:List.In dst old)by(eapply List.nth_error_In;exact Ar).
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Read:List.In dst((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=dst)by(apply(Ya8 s hp hp r dst Ready(proj1(proj1 Group dst Read)));congruence);subst dst.
assert(Ne:Yq r<>Yq src).
{ rewrite !map_app in ND;apply NoDup_app_remove_r in ND as Outer.
intro E;apply(NoDup_app_disj(map Yq old)(map Yq fresh)Outer(Yq src));[rewrite<-E;now apply in_map|now apply in_map]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold Ybz;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
destruct(proj1 Group src Member)as(Rs&Apart).
exists src;refine(conj Tx(conj Size(conj Rs(conj _(conj _(proj2 Group r src Read Member Ne)))))).
- destruct Rs as(Base&Width0&Wide&Live);intros b len C.
pose proof(YcF s hp _ _ _ _ Live Base Wide b len C)as B.
pose proof(Apart(n2w 88)_ b len Prefix C)as Order;unfold YU in Order;change(w2n(n2w 88:word 64))with 88 in Order;lia.
- intros b len C;pose proof(Apart buf 64 b len Buffer C);unfold YU in*;lia.
Qed.
End QboK.
Module QboL.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar QaK Qaa Qa0 Qde QaT Qbk QZ QJ Qab QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qez QEx.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKS Qnl QdZ QaDt.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6i QavE QPY QfA QaL QI0 QUh QauN QauL Qaa Qab QaT QaK.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Import QeL Qbi Qa7 Qaa QZ.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:Ybj s hp r ->Yiz s(Yq r)key ->memaddrs t=memaddrs s -> (forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->Yiz t(Yq r)key.
Proof.
intros Ready(i&count&keys&stride&ord&leaf&C&Lt&K&S&O&Read&E)Dom Keep.
assert(Header:YV r(Yq r)88)by(left;auto).
destruct Ready as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide _ _ Header)as(_&_&HeadEnd).
assert(Field:forall off val,off+8<=88 ->Yao s(Yq r)off val ->Yao t(Yq r)off val).
{ intros off val B(D&V);split;[rewrite Dom;exact D|unfold Yj in*;rewrite(Keep _ _ _ Header);[exact V|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
set(arr:=table_arrays_at r)in*;set(cap:=Yc9 arr).
destruct Live as(_&_&_&_&End&pos&next&live&slots& (_&_&_&Pos&_&_&_&_&_&Count&Order) &_).
destruct Count as(_&Count);destruct Order as(_&Order).
pose proof(proj2 C)as C0;pose proof(proj2 O)as O0;rewrite C0 in Count;injection Count as<-;rewrite O0 in Order;injection Order as Eq.
exists i,count,keys,stride,ord,leaf;split;[exact(Field 24 _ ltac:(lia)C)|split;[exact Lt|split;[exact(Field 32 _ ltac:(lia)K)|split;[exact(Field 8 _ ltac:(lia)S)|split;[exact(Field 48 _ ltac:(lia)O)|split;[|exact E]]]]]].
assert(Seg:YV r ord((cap+1)*8))by(right;right;right;split;[exact Eq|reflexivity]).
rewrite(Keep _ _ _ Seg);[exact Read|].
unfold YA,YfO;rewrite<-(n2w_w2n i)at 1 2;rewrite !word_mul_n2w,!Yo;unfold cap,arr in*;rewrite<-Eq in End;pose proof(w2n_lt hp);lia.
Qed.
End QboL.
Module QboM.
Import list.
Import pan_commonProps.
Import Qey.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qar Qaa Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaQ QaT QaL Qcv QZ QfA.
Import SiteTracker.
Import Qb7n QMw QZA Qa7 Qat Qaa Qay1 Qlr Qoq.
Definition YQW {F}(s t:state 64 F)tx:=Yj t tx 32=Yj s tx 32/\ forall hp src,Ybj s hp src ->Yj s tx 32=Word(Yq src) ->Ycd(YV src)s t.
Lemma Ygz8 {F}(s t:state 64 F)bs tx msg fence first owns X:YZ s bs tx msg fence first owns ->YjX s bs tx msg owns X ->Ycd X s t ->YQW s t tx.
Proof.
intros(h&os&fs&ws&P&Al&Lim&Block&Tx&Msg&Bound&End&Bs&Ts&Bl&Tr&Wa&G&_)Cov Keep.
specialize(Cov h os fs ws P Bl Tr Wa G).
assert(KeptWord:forall a,YiD bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cov a C)as(b&n&O&W);exact(Keep b n a O W). }
split.
- unfold Yj;apply KeptWord;right;left;unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
- intros hp src Rd Slot.
destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(q&At& ((_&S) &_)).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
change(Yj s tx 32=Word(Yq q))in S.
assert(src=q)by(apply(Ya8 s hp h src q Rd(proj1(proj1 G q Member)));congruence);subst q.
intros b len a Part W;apply KeptWord;right;right;right;exists src,b,len;auto.
Qed.
Lemma Ygz9 {F}(s t:state 64 F)tx hp src:YQW s t tx ->memaddrs t=memaddrs s ->be t=be s ->Ybj s hp src ->Yj s tx 32=Word(Yq src) ->Ybj t hp src.
Proof.
intros(_&Keep)Dom Byte Ready Slot;pose proof(Keep hp src Ready Slot)as W.
destruct Ready as(Base&Width&Wide&Contents);refine(conj Base(conj Width(conj Wide _))).
exact(Yl6 s t hp hp(Yq src)(Yav src)(table_stride src)(table_lanes src)(table_arrays_at src)Contents(N.le_refl _)Width eq_refl Dom Byte W).
Qed.
Lemma YgzA {F}(s t u:state 64 F)tx:YQW s t tx ->memaddrs t=memaddrs s ->be t=be s ->YQW t u tx ->YQW s u tx.
Proof.
intros First Dom Byte(Slot&Later);split;[exact(eq_trans Slot(proj1 First))|].
intros hp src Ready Field b len a Seg W.
exact(eq_trans(Later hp src(Ygz9 s t tx hp src First Dom Byte Ready Field)(eq_trans(proj1 First)Field)b len a Seg W)(proj2 First hp src Ready Field b len a Seg W)).
Qed.
End QboM.
Module QboN.
Import QVq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qar Qae Qaa Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import Qbh QaT QbA QbM Qbk QaL Qcv QZ QbC QfA QaC.
Import Qfi SiteTracker.
Import Qb7n QZA Qa7 Qas3 Qb8N Qbi QbS Qat Qaa QboD Qmv.
Theorem YgzB {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:let owns:=Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yn s hp ->Ypj s hp bo bo bs r ->forall b len,YezD s bs tx msg b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\YU b len buf 64/\ forall p size,YV r p size ->YU b len p size.
Proof.
intros owns(Runtime&h&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions&Other)Low Order Buf Tx Hp Row.
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct Row as(_&Slot&_&_&_&R&_);pose proof(proj2 Slot)as Field.
destruct(YAc s bs tx msg fence first hp owns Runtime Hp)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
pose proof Runtime as(ht&os0&fs0&ws0&Ptr&A&Max&BL&TL&MF&Fst&Bound&_).
assert(ht=hp)by(unfold Yn in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst ht.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold Ybz;right;right;right;right;right;auto).
assert(Buffer:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
assert(Find:forall rr,List.Forall2(YaU s bs)(block_rows++[YaJ])rr ->(forall q,List.In q rr ->Ybj s hp q) ->List.In r rr).
{ intros rr Bind Get;destruct(Ybo s bs _ _ YaJ Bind Member)as(xs&q&ys&Eq& (_&FieldQ) &_).
assert(J:List.In q rr)by(rewrite Eq;apply in_elt);change(Yj s bs 72=Word(Yq q))in FieldQ.
assert(q=r)by(apply(Ya8 s hp hp q r(Get q J)R);congruence);now subst q. }
assert(InOld:List.In r(old++fresh))by(apply in_or_app;left;apply(Find old B);intros q J;apply(proj1(proj1 G q(in_or_app _ _ _(or_introl J))))).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;apply(Find os Bl);intros q J;apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl J))))))).
pose proof(proj2(proj1 Gr r InR))as Apart.
intros b len C;destruct(Ygz2 s bs tx msg os fs ws ix b len Bl Tr Wa Name C)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&J& -> & -> &Diff)]]]].
- split;[lia|split;[unfold YU;lia|intros p k S;exact(Apart bs 80 p k ltac:(left;left;left;left;auto)S)]].
- split;[lia|split;[unfold YU;lia|intros p k S;exact(Apart tx 72 p k ltac:(left;left;right;auto)S)]].
- split;[lia|split;[unfold YU;lia|]];intros p k S.
assert(Own:owns fence(w2n first-w2n fence))by(left;right;auto).
specialize(Apart fence _ p k Own S);unfold YU in*;lia.
- assert(Head:YV ix(Yq ix)88)by(left;auto).
pose proof(Ydn s hp ix _ _ Ready Head)as Bounds;split;[lia|split].
+pose proof(Scratch buf 64 _ _(conj eq_refl eq_refl)Head);unfold YU in*;lia.
+intros p k S;assert(K:YNZ bs tx(old++fresh)p k)by(right;right;exists r;auto).
pose proof(IXapart p k _ _ K Head);unfold YU in*;lia.
- assert(Head:YV q(Yq q)88)by(left;auto).
destruct(proj1 Gr q J)as((Base&W&Wide&Live) &SepQ).
pose proof(YcF s hp _ _ _ _ Live Base Wide _ _ Head)as Bounds.
pose proof(SepQ(n2w 88)_ _ _ Prefix Head)as After;unfold YU in After;change(w2n(n2w 88:word 64))with 88 in After.
split;[lia|split].
+pose proof(SepQ buf 64 _ _ Buffer Head);unfold YU in*;lia.
+intros p k S;exact(proj2 Gr r q InR J ltac:(congruence)_ _ p k Head S).
Qed.
End QboN.
Module QboO.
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
Import lemmas.
Import Parameters.
Import alignment.
Import Qar Qae Qaa Qau QaP QT QJ Qab Qdr Qav5 Qeg.
Open Scope N_scope.
Import QaT QaL Qcv QZ QfA QaC.
Import Qfi SiteTracker.
Import Qb7n QZA Qa7 Qas3 Qb8N QbS Qat Qaa QboK QboM QboN Qlr.
Definition YgzC {F}(s:state 64 F)bs tx msg b len:=YezD s bs tx msg b len \/exists h src,Ybj s h src/\Yj s tx 32=Word(Yq src) /\YV src b len.
Lemma YgzD {F}(s t:state 64 F)bs tx msg(fence:word 64):w2n tx+72<=w2n fence ->Ycd(YgzC s bs tx msg)s t ->YQW s t tx.
Proof.
intros R Keep;split.
- unfold Yj;apply(Keep tx 72);[left;right;left;auto|unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia].
- intros hp src Ready Slot b len a Seg W;apply(Keep b len a);[right;exists hp,src;auto|exact W].
Qed.
Theorem YgzE {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r:let owns:=Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->88<=w2n bs ->w2n bs<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yn s hp ->Ypj s hp bo bo bs r ->forall b len,YgzC s bs tx msg b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\YU b len buf 64/\ forall p size,YV r p size ->YU b len p size.
Proof.
intros owns Tables Low Order Buf Tx H Row b len[Old|(h&q&Rd&Slot&Seg)].
- exact(YgzB s bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp r Tables Low Order Buf Tx H Row b len Old).
- pose proof Row as(_&SlotR&_&_&_&Ready&_).
destruct(Ygz7 s bs pl rows count bo arr tx log buf msg fence first packet stop hp r(proj1 Tables)H Low Tx SlotR Ready)as(src&Field&_&R&Bounds&Away&Both).
assert(q=src)by(apply(Ya8 s h hp q src Rd R);congruence);subst q.
exact(conj(Bounds b len Seg)(conj(Away b len Seg)(fun p size C=>Both b len p size Seg C))).
Qed.
End QboO.
Module QboP.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QbA QaT Qbk QZ QG QJ Qaf Qab QU QT QN Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qez QEx.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKS Qnl QdZ QaDt.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6i QavE QPY QfA Qawd QaL QI0 QUh QauN QauL Qab QaT QU.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Theorem YgzF {F}(initial x en:state 64 F)bs pl rows n bo arr tx log builder msg fence first:code initial=Yi ->reached QG.entry_call initial YcB x ->reached YcB x index_body en -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log builder msg fence first ->exists addr tab,Ya en(strlit "addr")addr/\Yj en tx 16=Word tab/\Yiz en tab addr.
Proof.
intros C Start At Capture G.
destruct(YeAU YcB initial x en eq_refl eq_refl C Start At)as(caller&addr&Call&In&Arg&Entry).
destruct(YeAj YcB initial x caller addr iteration_index_scope C Start Call In)as(b&item&finish&aw&i&value&Iter&Aw&T&I&Item&Origin&Exit).
pose proof(YeAp x b(YJ _ _ C _ _ Start)Iter)as ->.
assert(Frame:Yl en=Yl x)by congruence.
destruct G as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&Rows&_&Group&_).
set(spec:=Build_record_table 16 20 24 32).
destruct(Ybo x tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&r&ys&Eq& (_&Field) &Width&_).
change(Yj x tx 16=Word(Yq r))in Field.
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Ready.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yl item)=memaddrs(Yl x));now rewrite Origin).
destruct(YeFd x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(Yl item)a=memory(Yl x)a);now rewrite Origin))as(cnt&Count&RowsAt).
assert(E:aw=Yq r)by(pose proof(Capture aw Aw);congruence);subst aw.
destruct(Ybkk _ _ _ _ _ _ T I Count Item)as[Bad|(Less&Body)];[discriminate Bad|].
destruct(RowsAt i Less)as(keys&stride&ord&leaf&Keys&Str&Order&Read&_).
destruct(Ybkh _ _ _ _ _ _ _ _ _ T I Keys Str Order Read Body)as(v&Id);injection Id as Addr _.
exists addr,(Yq r);split;[exact Arg|split;[change(Yj(Yl en)tx 16=Word(Yq r));rewrite Frame;exact Field|]].
change(Yiz(Yl en)(Yq r)addr);rewrite<-Origin in Frame;rewrite Frame;change(Yiz item(Yq r)addr).
exists i,cnt,keys,stride,ord,leaf;repeat first[split;[assumption|]|assumption].
Qed.
End QboP.
Module QboQ.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qaa QbC Qa0 Qde QbA QaT Qbk QZ QQ QG QJ QY Qab QU QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qez QEx.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKS Qnl QdZ QaDt.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q6i QavE QPY QfA QaL QI0 QUh QauN QauL Qaa Qab QaT QU.
Local Abbreviation index_body:= (Yh guestFn_idx_start_account).
Import QboL QboP Qb3R QaQ QaL QaC QZ Qew QauM Qaa QbS QKI Qba.
Theorem YgzG {F}(initial x en u:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in mapped initial ->reached QG.entry_call initial YcB x ->reached YcB x index_body en ->reached index_body en(Yrd false)u -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YZ en bs tx msg fence first owns ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->w2n buf+64<=w2n tx ->exists addr tab,Ya u(strlit "addr")addr/\Yj u tx 16=Word tab/\Yiz u tab addr.
Proof.
intros base owns M Root At Miss Capture R Group KB Hi.
destruct(YgzF initial x en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)Root At Capture R)as(addr&tab&Arg&Slot&Key).
destruct(YeAf initial en u buf addr(proj1 M)(reached_trans _ _ _ _ _ _ Root At)Miss KB Arg ltac:(pose proof(w2n_lt tx);lia))as(Au&Write).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(YemD en u bs tx msg fence first owns buf 64 Group Own ltac:(lia)Hi Write)as(Field&_).
destruct Group as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&Rows&_&G&_).
set(spec:=Build_record_table 16 20 24 32).
destruct(Ybo en tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs&q&ys&Eq& (_&E) &Width&_).
change(Yj en tx 16=Word(Yq q))in E;rewrite E in Slot;injection Slot as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 G q InQ)as(Ready&Apart).
exists addr,(Yq q);split;[exact Au|split;[exact(eq_trans Field E)|]].
apply(indexed_row_key_segment_frame en u h q addr Ready Key(YbJ _ _ _ _ Miss)).
intros b len a Seg Cell;apply Write;destruct(Apart buf 64 b len Own Seg);unfold YA in Cell;[right|left];lia.
Qed.
End QboQ.
Module QboR.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QZ QQ QG QJ Qaf QY Qab QU QT QN Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q Qb7 QcR Qan Qah Qai QbL9 QKI.
Import alignment.
Import QgI Qb6Y Qb7h QbLA QbLB Qaw.
Theorem YgzH input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yrd false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG s msg ->evaluate(Yrd false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\YbG t msg.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye4p false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yiz g aw addr)by(change(Yiz(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfoj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
pose proof(Yfol input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YnJ s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YnJ m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
split.
- exact(Frame z t Exit(Yexv start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yab _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa Alloc)).
- exact(YnJ z t msg Exit(Yfok start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yab _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa Alloc)).
Qed.
End QboR.
Module QboS.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QZ QQ QG QJ Qaf QY Qab QU QT QN Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q Qb7 QcR Qan Qah Qai QbL9 QKI.
Import alignment.
Import QbLB Qaw QAg Qb7i QbLC.
Theorem YgzI input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yrd false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->evaluate(Yrd false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YmW s t tx(Yfd owns lo bs arr buf).
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye4p false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yiz g aw addr)by(change(Yiz(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfoj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
destruct(Yfom input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as(Rd&Rw).
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
destruct(Yexw start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Frame m a After Ready)Alloc)as(Ad&Aw).
set(wanted:=Yfd owns lo bs arr buf).
assert(ReadObs:YmW g m tx wanted).
{ split;[exact Rd|intros w(Lo&_&_&_&b&n0&O&Cell);exact(Rw b n0 w O Cell Lo)]. }
assert(AllocObs:YmW a z tx wanted).
{ split;[exact Ad|intros w(_&Lw&R&Buf&_);apply Aw;[exact Lw|destruct R;auto]]. }
exact(Yu2 s g t tx wanted(YE0 s g tx wanted En) (Yu2 g m t tx wanted ReadObs(Yu2 m a t tx wanted(YE0 m a tx wanted After) (Yu2 a z t tx wanted AllocObs(YE0 z t tx wanted Exit))))).
Qed.
End QboS.
Module QboT.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Qab QaP QQ QJ Q8E Qeg QasP QasQ QKI QaN.
Section BuilderIndex.
Context {F:Type}(start:state 64 F)(buf addr slot:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body true).
Definition YgzJ p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->P(Yl s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(Yl t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YBw p ->reached index_body start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t).
Hypothesis Miss:YgzJ(Yrd true).
End BuilderIndex.
End QboT.
Module QboU.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Qab QaP Qfn QJ Qaf Qeg Qzv QKI.
Theorem YgzK {F}root(start s t:state 64 F)addr key buf rv:code start=Yi ->reached root start(Yrd true)s ->Ya s(strlit "addr")addr ->Ya s(strlit "key")key ->Ya s(strlit "kb")buf ->evaluate(Yrd true,s)=(Some(panSem.Return rv),t) ->exists getter mid pre last val,reached root start(YTz true)getter/\ Yl getter=Yl s/\Ya getter(strlit "addr")addr/\Ya getter(strlit "key")key/\ evaluate(YTz true,getter)=(Some(panSem.Return val),mid) /\ reached root start(YhT true)pre/\Yl pre=Yl mid/\ Ya pre(strlit "kb")buf/\Ya pre(strlit "addr")addr/\Ya pre(strlit "key")key/\evaluate(YhT true,pre)=(Some(panSem.Return rv),last) /\ Yl t=Yl last/\clock t=clock last/\clock last<=clock mid.
Proof.
intros C At Addr Key Buf Run;unfold Yrd in At,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
assert(Time:clock last<=clock mid)by(exact(evaluate_clock _ _ _ _ Tail)).
rewrite(YJ _ _ C _ _ At)in Look.
cbn[Ye4o]in Look;cbn[extra.OPT_MMAP eval]in Args;rewrite Addr,Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YTz true,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
eexists;exists mid;eexists;exists last,val;split;[exact Enter|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Get|split;[exact Post|split;[reflexivity|]]]]]]].
repeat split;try assumption;try(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption).
Qed.
End QboU.
Module QboV.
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
Import QN QT QU Qa1 QaD Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcE QfC Qab QaP QQ Qbc Qfn QJ Qaf Q8E Qew Qeg QasP QasQ QKI QwM QaN.
Section BuilderIndex.
Context {F:Type}(start:state 64 F)(buf addr slot:word 64)(P Q:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body true).
Definition YgzL p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->P(Yl s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Q(Yl t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YBw p ->reached index_body start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t).
Hypothesis Hit:forall s,P s ->Q s.
Hypothesis Miss:YgzL(Yrd true).
Lemma YgzM p q:YBw p ->falls_through p=true ->YgzL q ->YgzL(Seq p q).
Proof.
intros Piece Fall Next s t rv At K A S Live Run;destruct(YaE _ _ _ _ _ Fall Run)as(mid&Put&Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L&G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|unfold Ya;rewrite L;exact A|unfold Ya;rewrite L;exact S|exact G|exact Tail].
Qed.
Lemma YgzN retshape args g e:YgzL(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yrd true))).
Proof.
intros s t rv At K A S Live Run;destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(YJ _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YwX _ mid val(YJ _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by(exact Frame);rewrite Exit.
destruct(Ye4r _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit&Body)].
- rewrite H,Fr;exact(Hit _ Live).
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A|unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.
Theorem YgzO {F}(start:state 64 F)(buf addr slot:word 64)(P Q:state 64 F->Prop):mapped start -> (forall p s t,YBw p ->reached(builder_index_body true)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s/\P(Yl t)) -> (forall s,P s ->Q s) ->YgzL start buf addr slot P Q(Yrd true) ->forall t rv,FLOOKUP(globals start)Ybt=Some(ValWord buf) ->Ya start(strlit "addr")addr ->Ya start(strlit "key")slot ->P(Yl start) ->evaluate(builder_index_body true,start)=(Some(panSem.Return rv),t) ->Q(Yl t).
Proof.
intros M Key Hit Miss t rv B A S Live Run.
assert(At:reached(builder_index_body true)start(builder_index_body true)start)by(apply reached_root).
cbn[builder_index_body]in At,Run.
all:destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
all:rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
all:change(FLOOKUP(globals start)Ybt=Some x)in Read;rewrite B in Read;injection Read as<-.
all:rewrite Final;change(Q(Yl last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>lazymatch type of Miss with YgzL _ _ _ _ _ _ _=>assert(Prefix:YgzL start buf addr slot P Q q); [|exact(Prefix en last rv Visit(YaT _ _ _) (Yat start(strlit "kb") (ValWord buf) (strlit "addr")addr ltac:(discriminate)A) (Yat start(strlit "kb") (ValWord buf) (strlit "key")slot ltac:(discriminate)S)Live Tail)]end end.
all:repeat first[solve[eapply YgzN;[exact M|exact Hit|exact Miss]]|eapply YgzM;[exact Key|unfold YBw;auto 6|reflexivity|]].
Qed.
End QboV.
Module QboW.
Import Base.
Import words.
Import list.
Import panSem.
Import QaQ Qau QI0 QboL Qay1 Qaa Qar QaT QZ Qab.
Open Scope N_scope.
Definition YnD {F}(s:state 64 F)tx addr:=exists tab,Yj s tx 32=Word tab/\Yiz s tab addr.
Lemma YgzP {F}(s t:state 64 F)tx key:Yl t=Yl s ->YnD s tx key ->YnD t tx key.
Proof.
intros E;change(YnD(Yl s)tx key ->YnD(Yl t)tx key);now rewrite E.
Qed.
Lemma YgzQ {F}(s t:state 64 F)bs tx msg fence first owns buf addr:YZ s bs tx msg fence first owns ->owns buf 64 ->w2n buf+64<=w2n tx ->YnD s tx addr ->memaddrs t=memaddrs s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->YnD t tx addr.
Proof.
intros(hp&old&fresh&warm&H&A&M&Bs&Tx&Rest)Own Before(tab&Slot&Key)Dom Keep.
destruct Rest as(_&_&_&_&_&_&Tr&_&Group&_).
destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&V) &_)).
change(Yj s tx 32=Word(Yq src))in V;rewrite Slot in V;injection V as Eq;subst tab.
assert(Member:List.In src((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
destruct(proj1 Group src Member)as(Ready&Apart).
exists(Yq src);split.
- unfold Yj in*;rewrite Keep;[exact Slot|right;rewrite Yo by(pose proof(w2n_lt fence);lia);lia].
- apply(indexed_row_key_segment_frame s t hp src addr Ready Key Dom).
intros b len a Seg Cell;pose proof(Apart buf 64 b len Own Seg)as Away;apply Keep;unfold YA in Cell;unfold YU in Away;lia.
Qed.
End QboW.
Module QboX.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qaa QbC Qa0 Qde QaT Qbk QQ QJ Qab Qac QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q QbL9 QKI Qzv QboQ Qb7k Qav7 Q8E Qew QfA.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import alignment.
Import QgI Qb6Y Qb7l QboR QAg QboS QboT QboU QboV QboW.
Theorem YgzR {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in let Inv:=fun u=>(Tables u/\YbG u msg) /\YmW en u tx wanted in mapped en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->Tables en ->YbG en msg ->YnD en tx addr -> (forall s z v,reached index_body en(YTz true)s ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->Inv s ->YnD s tx addr ->evaluate(YTz true,s)=(Some(panSem.Return v),z) ->Inv z) -> (forall s z v,reached index_body en(YhT true)s ->Ya s(strlit "kb")buf ->Ya s(strlit "addr")addr ->Ya s(strlit "key")slot ->Inv s ->evaluate(YhT true,s)=(Some(panSem.Return v),z) ->Inv z) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->Inv t.
Proof.
intros owns Tables Inv M KB Ad K Low Hi Away Init Stable Origin Get Alloc Run.
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E((T&Sep) &O);split;[split;[exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E T)|exact(YnJ u v msg E Sep)]|].
exact(Yu2 en u v tx wanted O(YE0 u v tx wanted E)). }
assert(Id:forall a:state 64 F,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(Transfer(Yl t)t(eq_sym(Id t))).
set(P:=fun u=>Inv u/\YnD u tx addr).
assert(Pframe:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(T&O);exact(conj(Transfer u v E T)(YgzP u v tx addr E O)). }
refine(YgzO en buf addr slot P Inv M _ _ _ t ret KB Ad K(Pframe en _(Id en)(conj(conj(conj Init Stable)(YE0 en en tx wanted eq_refl))Origin))Run).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ M Reach)as Ma.
split;[exact(proj1(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Pframe b _(Id b));destruct(Pframe(Yl a)a(eq_sym(Id a))Ta)as(((T&S) &O) &Ix).
destruct(Yexy a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi T Ev)as(Tb&Fd&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
split;[|exact(YgzQ a b bs tx msg fence first owns buf addr(proj1 T)Buf Hi Ix(proj1(evaluate_invariants _ _ _ _ Ev))Words)].
split;[exact(conj Tb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi T S Ev))|].
apply(Yu2 en a b tx wanted O);split;[exact Fd|intros w X;exact(Words w(Away w X))].
- intros u(I&_);exact I.
- intros a b v Reach Key A S Ta Ev.
destruct(YgzK index_body en a b addr slot buf v(proj1 M)Reach A S Key Ev)as(g&mid&pre&last&val&G&Fg&Ag&Kg&Rg&Site&Fp&Bp&Ap&Sp&Rp&Fb&_).
apply(Transfer b _(Id b));apply(Transfer last b Fb).
refine(Alloc pre last v Site Bp Ap Sp _ Rp);apply(Transfer mid pre Fp).
destruct(Pframe(Yl a)g(eq_trans Fg(eq_sym(Id a)))Ta)as(Tg&Ig);exact(Get g mid val G Ag Kg Tg Ig Rg).
Qed.
End QboX.
Module QboY.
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
Import QeW Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboX.
End QboY.
Module QboZ.
Import Qai.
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
Import QQ QY Qgj QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qas3 QcI QasJ QasI QasH Q6B Qgq QasK.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YFb;eassumption]]. Qed.
Import Qa7 QboI QXd.
Theorem YgzS input ctxt s0 k sys s t lower bs bo out hp r key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_pre_tx_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypj s hp bo out bs r ->YaR s hp r ->w2n bs+80<=w2n(Yq r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->YJ2 hp r key -> (forall before mid q,reached(Yh guestFn_get_pre_tx_storage)s Ycs before ->Ypj before mid bo out bs q ->Yq q=Yq r ->YFF before(YF8 bs q)) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaR t stop q/\Ypj t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Ydz7(Yh guestFn_get_pre_tx_storage)s s t key rv(reached_root _ _) (proj1 Ms)A Run)as[Frame|(en&fin&before&last&val&Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exists hp,r;split;[change(Yn(Yl t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];split;[exact(YiF s t hp r Frame Link)|exact(Y8w s t hp bo out bs r Frame Row)].
- pose proof(Y8w s en hp bo out bs r Entry Row)as RowEn.
pose proof(YiF s en hp r Entry Link)as LinkEn.
change(Yn(Yl s)hp)in H;change(mapped(Yl s))in Ms;rewrite<-Entry in H,Ms.
destruct(Ygz4 en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)as(mid&q&Ptr&Am&Span&Address&Loc&New&Kept).
pose proof(Y8w fin before mid bo out bs q Back Kept)as Ready.
pose proof(YiF fin before mid q Back New)as Linked.
change(Yn(Yl fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((Yh guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(Ycs,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((Yh guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(Ye4l input ctxt s0 k sys before last lower bs bo out mid q rv D Sys Site U P Ready Linked Ptr Am(proj2 Span)Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address)Read End)as(stop&HP&Align&Bound&L&R).
exists stop,q;split;[change(Yn(Yl t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];split;[exact(YiF last t stop q Exit L)|exact(Y8w last t stop bo out bs q Exit R)].
Qed.
End QboZ.
Module Qboa.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QN QT QJ QaN Qc4.
Import ProtectedGlobal.
Import QaX QaT QgU QbX Qab Qau Qfq Qa7 Qgq Qeg Qe3 QbJ QaP QhS Qms Qhi Qj0 Qh8 QaYA Qbb QfC QwM QasP Qao Qa6 Qf1 Qva Qke Qof QlW QqB QhC Q8U QtE Qa0a Q0y Qa0y Q0j QHP QaBZ QaEI Q0U QaEJ Qhl Qgv QXi Qha QdP QaR Qqm Q8m QaZt QiY QaY7 QayE QayG Qsu QO2 QPC Q8C Qcw QaoF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation Yp1:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Lemma cache_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YFb;eassumption]]. Qed.
  Import QayN.
  End Qboa.
Module Qbob.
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
Import QeW Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF QEo QAj QayY QayN QboG.
End Qbob.
Module Qboc.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdr QaC QbW Qzv Qew Qat Qci QZ QT Qag QU Qeh Qaw QbS Qan QbO9 Qah QgI QAg QI0 QboX QboW QgF QQ QcR Qac Qai Q6B Qaq QJ QaW QRE Qb6Z Qfi Qk3 QEo Qb6c Qcr QY QMw Qar Qau QG Qb6b Qar6 QAj QayN Qlr Qb9f QasI Qae Qad.
Open Scope N_scope.
Local Abbreviation Yhz:=(YhT true).
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
  Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ydz8.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycs) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgzT input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) ->YFF s X ->Tables s ->YbG s msg ->YjX s bs tx msg owns X ->Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X -> (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YA b n a) ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Tables t/\YbG t msg) /\YmW s t tx wanted.
Proof.
intros owns Tables Decl start Sys At U Pair H Al Low Limit Nib Bounds Cache Ts Stable Cover Dc Ic Wc Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yab _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YhV Ycs s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgD s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(Ycs,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Ycs,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,X b n ->YA b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B&Size&End&Sponge&Nibbles);pose proof W as(L&E).
apply(Yf39 input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
split;[split|split].
- apply(Yd6 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h p r z=>forall b k,YeE t h dir p r z b k ->X b k)).
exact(YewK s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(YewM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yaf false)ltac:(cbn;tauto))D Byte Cover Ic Words).
- exact(YewL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
Theorem YgzU {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yhz s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall b n,X b n ->YU b n buf 64) ->YBc s hp buf X ->Tables s ->YbG s msg ->YjX s bs tx msg owns X ->Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X -> (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YA b n a) ->evaluate(Yhz,s)=(Some(panSem.Return ret),t) -> (Tables t/\YbG t msg) /\YmW s t tx wanted.
Proof.
intros owns Tables M Base Root H Al Limit Low Buf End Align K Bounds Away Live Ts Stable Cover Dc Ic Wc Run.
destruct(YewO initial s t hp buf ret bs tx msg fence first owns X M Base Root H Al Limit Low Buf End Align K Bounds Away Live(proj1 Ts)Cover Run)as((top&P&Al' &Span&Ix) &Runtime&Words).
pose proof(path_mapped _ _ _ _ M Root)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof(storage_allocation_frame_keys)as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&At);exact(Yap _ _ Closed(Yhz,s)(proj1 Ms)At _ _ Run). }
split;[split|split].
- apply(Yd6 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h p r z=>forall b k,YeE t h dir p r z b k ->X b k)).
exact(YewK s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X Ms Dc H P Al' Span Cover Ic Names D Byte Words).
- exact(YewM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yaf false)ltac:(cbn;tauto))D Byte Cover Ic Words).
- exact(YewL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
Theorem YgzV input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower ret(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_pre_tx_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->Tables s ->YbG s msg ->Ya s(strlit "addr")addr ->Yj s tx 32=Word outer ->Yiz s outer addr -> (forall a,wanted a ->exists b n,owns b n/\YA b n a) -> (forall u hp,reached(Yh guestFn_get_pre_tx_storage)s Ycs u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFF u X/\YjX u bs tx msg owns X/\ Yxn u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a)) ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Tables t/\YbG t msg) /\YmW s t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low Initial Sep Arg Slot Row Owned Cache Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
refine(YfxY s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer ret wanted Ms Initial Sep Arg Slot Row Owned _ Run).
intros u v Reach Local Tu Su Tail.
pose proof(proj1 Tu)as(hp&os&fs&ws&H&Al&Limit&Before&Tx&Fence&After&Bound&_).
destruct(Cache u hp Reach Tu H)as(nib&X&Nib&Bounds&Sites&Cover&Dc&Ic&Wc).
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Tail in Time;cbn[snd]in Time.
exact(YgzT input ctxt s0 k sys u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X wanted D Sys(reached_trans _ _ _ _ _ _ At Reach)U Pair H Al ltac:(lia)Limit Nib Bounds Sites Tu Su Cover Dc Ic Wc Tail ltac:(lia)).
Qed.
Theorem YgzW input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->Tables en ->YbG en msg -> (forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YA b n a) ->YnD en tx addr -> (forall u hp,reached index_body en Ycs u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFF u X/\YjX u bs tx msg owns X/\ Yxn u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a)) -> (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\YBc u hp buf X/\YjX u bs tx msg owns X/\ Yxn u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a)) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Tables t/\YbG t msg) /\YmW en t tx wanted.
Proof.
intros owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YgzR en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot ret wanted(path_mapped _ _ _ _ M Root)KB A K BsHi BufHi Away Init Sep Source _ _ Run).
- intros g z v G Arg Key((Tg&Sg) &Og) (outer&Slot&Row)Get.
pose proof(YaP _ _ _ _ G)as Time;rewrite Run,Get in Time;cbn[snd]in Time.
destruct(YgzV input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg Slot Row Owned(fun u hp Path=>Cache u hp(reached_trans _ _ _ _ _ _ G Path))Get ltac:(lia))as(Post&O).
exact(conj Post(Yu2 en g z tx wanted Og O)).
- intros u z v Site Key Arg Slot((Tu&Su) &Ou)Alloc.
pose proof(proj1 Tu)as(hp&os&fs&ws&H&Pal&Limit&Before&Tx&Fence&After&Bound&_).
destruct(Fresh u hp Site Tu H)as(X&Bounds&Aside&Live&Cover&Dc&Ic&Wc).
destruct(YgzU start u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp v X wanted M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)H Pal Limit ltac:(lia)ltac:(unfold sourceBase in Low;lia)ltac:(lia)Al Key Bounds Aside Live Tu Su Cover Dc Ic Wc Alloc)as(Post&O).
exact(conj Post(Yu2 en u z tx wanted Ou O)).
Qed.
End Qboc.
Module Qbod.
Import Qbob.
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
Import QeW Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF QEo QAj QayY QayN QboG QboH.
End Qbod.
Module Qboe.
Import QaP.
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
Import QeW Qju Qcv Qau QbC QcJ Qar Qfq QaT Qa7 QT QJ QZ QaP Qbi Qiq Qdr Qbk QbA Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qiq QbC Qab QJ Qar.
Open Scope N_scope.
Import Qbi Qbk QbA Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qfi Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF QAj QayY QayN QboG QEo Qas3.
Lemma YgzX {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp r:registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Ypj en hp bo bo bs r ->forall b len,YV r b len ->w2n bs+80<=w2n b.
Proof.
intros(_&top&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&_) (_&Slot&Low&Cap&_&Ready&_)b len Piece.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo en bs _ _ YaJ B Member)as(xs&q&ys&Eq&Bind&_).
assert(InR:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 G q InR)as(Rq&Aq).
assert(E:Yq r=Yq q)by(pose proof(proj2 Slot)as S;pose proof(proj2 Bind)as V;change(Yj en bs 72=Word(Yq q))in V;congruence).
assert(r=q)by(exact(Ya8 en hp top r q Ready Rq E));subst q.
set(regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold Ybz;right;right;right;right;right;auto).
pose proof(Aq _ _ b len Pref Piece)as Dis;unfold YU in Dis;change(w2n(n2w 88:word 64))with 88 in Dis.
destruct Ready as(Base&Width&Wide&Content);pose proof(YcF en hp _ _ _ _ Content Base Wide b len Piece)as Range;lia.
Qed.
End Qboe.
Module Qbof.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qgq.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YFb;eassumption]]. Qed.
Import Qa7.
End Qbof.
Module Qbog.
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
Import Qju Qcv Qau Qar Qfq Qae QaT Qa7 QU QQ QT QJ QZ QaP QbW QaQ Qiq Qdr Qbk QbA Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qaa Qiq Qey QQ Qab QJ Qar Qae Qad.
Open Scope N_scope.
Import Qbk QbA Qa7 QaQ Qa8 Qyj Qag Qlr QMw Qzv QG.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QMw ProtectedGlobal Qaa Qb6b.
Import panLang.
Example storage_allocation_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k YO4)(functions guestAst) &&keeps_key k YO4 Yhz) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QkU Qfj QVq Qey QZA QcI Qas3.
Theorem YgzY {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yhz s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall b n,X b n ->YU b n buf 64) ->YBc s hp buf X ->YZ s bs tx msg fence first region ->YjX s bs tx msg region X ->Ypj s hp bo out bs r ->YaR s hp r ->evaluate(Yhz,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\YaR t top r/\Ypj t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Link Run.
destruct(YewO initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)as((top&Pt&AlT&Span&Ix) &Runtime&Words).
destruct(YAc s bs tx msg fence first hp region Tables H)as(os&fs&ws&B&T&W&Group&_).
assert(Keep:forall a,YiD bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p&len&R&Cell);exact(Words p len a R Cell). }
destruct Row as(Bs& (D&Old) &BL&BH&Lo&R&Str&Outside&Miss&Sep).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ B Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj s bs 72=Word(Yq q))in Field.
assert(q=r)by(apply(Ya8 s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:YaR t top r).
{ apply(Yrr t hp top r(proj1 Span));apply(YeM s t hp r Link Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span(conj L _)))).
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BLt&Tx&Fence&After&Bound&BsT&_).
refine(conj BsT(conj(conj _ _) (conj BL(conj _(conj Lo(conj(proj1 L)(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold Yj in Old|-*;rewrite Keep;[exact Old|left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End Qbog.
Module Qboh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qgq QasP.
Definition builder_index_body(storage:bool):=Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account).
End Qboh.
Module Qboi.
Import QboY Qboa.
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
Import QeW Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF QEo QAj QayY QayN.
End Qboi.
Module Qboj.
Import QboY Qboa.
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
Import QeW Qju Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qab QJ.
Open Scope N_scope.
Import Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF QEo QAj QayY Qboi QayN.
End Qboj.
Module Qbok.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qci QT Qag QU QayM Qqa Qaw Qan Qah Qd6 QgF QQ Qac Qai Qdh Q6B Qgq Qaq QJ Qab Qas3 QasK Qcr Qoq QrW QY QaL QN Qar Qau QG Qar6 QayN QayE QasI Qae Qa7 QayL Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation Yp1:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Lemma cache_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YFb;eassumption]]. Qed.
  Theorem YgzZ input ctxt s0 k sys u v lower bs bo out hp r key rv(P:word 64->N->Prop)ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yp1 u ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypj u hp bo out bs r ->Yn u hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs -> (forall b n,P b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->Yau P r ->sourceBase<=w2n ws ->YbY u hp ws item ->Yau P item -> (forall b n,YY9 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YY9 ws item)r -> (forall before cache h,reached Yp1 u Ycs before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycs,before))) ->YbY before h ws item ->reached Ycs before YwA cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Ya u(strlit "addr")key ->evaluate(Yp1,u)=(Some(panSem.Return rv),v) ->lower<=clock v -> (exists stop,Yn v stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy) /\ forall b n a,P b n ->YA b n a ->memory v a=memory u a.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
split.
{ destruct(YhV Yp1 u v(w2n hp)rv(proj1 Mu)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Span).
pose proof(Qaw.Yab _ _ _ D)as Base.
assert(Range:YgD u).
{ exists hp;split;[exact H|unfold Yuj;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);pose proof(proj1(proj2(proj2(proj2 Row))));split;[lia|exact(conj Hi Al)]]. }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(Yp1,u)(reached_trans _ _ _ _ _ _ Sys At)eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Pt&_&_&Align).
unfold Yn in Ptr;rewrite Ptr in Pt;injection Pt as<-.
exists stop;auto. }
intros b n a Pb Cell.
destruct(Ydz7 Yp1 u u v key rv(reached_root _ _)(proj1 Mu)A Run)as[Frame|(en&fin&before&last&rv' &Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exact(f_equal(fun x=>memory x a)Frame).
- pose proof(Y8w u en hp bo out bs r Entry Row)as RowEn.
assert(Hen:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
pose proof RowEn as(Bs&Slot&_&_&_&Ready&_).
destruct(YpK en fin bs(Yq r)rv'(proj1 Men)Bs Slot Mark)as(en2&fin2&val&k2&E2&X2&_&T&K&V&SetRun).
assert(Ready2:Ybj en2 hp r).
{ destruct Ready as(L&W&Wd&C);split;[exact L|split;[exact W|split;[exact Wd|]]].
apply(Yl6 en en2 hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl).
- change(memaddrs(Yl en2)=memaddrs(Yl en));rewrite E2;reflexivity.
- change(be(Yl en2)=be(Yl en));rewrite E2;reflexivity.
- intros b0 n0 c0 _ _;change(memory(Yl en2)c0=memory(Yl en)c0);rewrite E2;reflexivity. }
assert(H2:Yn en2 hp)by(change(Yn(Yl en2)hp);rewrite E2;exact Hen).
assert(M2:mapped en2)by(change(mapped(Yl en2));rewrite E2;exact Men).
assert(SetKeep:forall(Q:word 64->N->Prop),(forall b n,Q b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau Q r ->forall b n a,Q b n ->YA b n a ->memory fin a=memory en a).
{ intros Q QB QA b0 n0 a0 Qb Ca;destruct(QB b0 n0 Qb)as(Q1&Q2&Q3).
change(memory(Yl fin)a0=memory(Yl en)a0);rewrite X2,<-E2;change(memory fin2 a0=memory en2 a0).
exact(Yk7 en2 fin2 hp r k2(n2w 1)val Ready2 H2 Hi M2 T K V SetRun b0 n0 a0 Q1 Q2 Q3(proj1(YfH Q r)QA b0 n0 Qb)Ca). }
assert(Rec:memory fin a=memory en a).
{ refine(SetKeep P _ Apart b n a Pb Cell);intros b0 n0 Q;destruct(Bounds b0 n0 Q)as(Q1&Q2&Q3&_);lia. }
destruct(YhV(Yh guestFn_record_pre_state_read)en fin(w2n hp)rv' (proj1 Men)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hen(conj(N.le_refl _)Hi)))Mark)as(mid&Ptr&Span).
assert(BeforeBs:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yl before))(strlit "bs")=Some(ValWord bs));rewrite Back.
change(FLOOKUP(globals fin)(strlit "bs")=Some(ValWord bs)).
rewrite(Yap _ _(proj1 Qdh.block_pointer_after_init)(Yh guestFn_record_pre_state_read,en)(proj1 Men)eq_refl _ _ Mark);exact Bs. }
change(Yn(Yl fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Mb.
assert(WsG:FLOOKUP(globals fin)(strlit "ws")=FLOOKUP(globals en)(strlit "ws")).
{ change(FLOOKUP(globals(Yl fin))(strlit "ws")=FLOOKUP(globals(Yl en))(strlit "ws"));rewrite X2,<-E2.
exact(Yap _ _(proj1 cache_setter_retains_ws)(Yh guestFn_htab_set,en2)(proj1 M2)(proj2 cache_setter_retains_ws)_ _ SetRun). }
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
assert(WB:YbY before mid ws item).
{ apply(Yxv fin before mid ws item Back).
apply(YeM1 en fin hp mid ws item(Yxv u en hp ws item Entry WC)(proj1 Span)Dom Byte WsG).
exact(SetKeep _ CacheBounds CacheApart). }
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate(Yp1,u)))<=clock(snd(evaluate(Ycs,before))))by exact(cache_return_clock _ _ _ _ Reach).
rewrite Run,Read in C;cbn in C;lia. }
assert(EndB:lower<=clock(snd(evaluate(Ycs,before))))by(rewrite Read;exact End).
assert(Sites:YFF before P).
{ apply(YeM0 start before P lower M(Qaw.Yab _ _ _ D)U Pr(reached_trans _ _ _ _ _ _ Sys Site)EndB Mb).
intros cache AtC;destruct(Entries before cache mid Reach Ptr(proj2 Span)EndB WB AtC)as(h' &Hc&Wc).
exists ws,(Yq item);split;[exact WsLow|exists h',item;exact(conj Hc(conj eq_refl(conj Wc CacheSep)))]. }
destruct(Bounds b n Pb)as(B88&B24&Bhp&Bbs).
assert(Suffix:memory last a=memory before a).
{ refine(storage_suffix_word input ctxt s0 k sys before last rv bs mid a lower P D Sys Site U Pr Ptr(proj2 Span)BeforeBs Floor _ _ Sites Read End).
- unfold YA in Cell;lia.
- exists b,n;split;[exact Pb|split;[exact Cell|split;[exact B88|split;[exact B24|lia]]]]. }
rewrite(f_equal(fun x=>memory x a)Exit:memory v a=memory last a),Suffix.
rewrite(f_equal(fun x=>memory x a)Back:memory before a=memory fin a),Rec.
exact(f_equal(fun x=>memory x a)Entry).
Qed.
End Qbok.
Module Qbol.
Import Qeg.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaD Qbok QbW Q8E QeV QasP Qew QZ QT Qag QU Qaw Qan Qaa Qah QwM QaN QQ QKI QasH Qac Qai ProtectedGlobal Q6B QJ Qab Qas3 QasK Qfn Qoq QY QaL QN Qa1 Qar Qau QG Qar6 Qb4s QayN Qlr QayE QayG Qae Qa7 QcE Qad Qcx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation Yp1:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Theorem Ygza {F}(s t:state 64 F)p buf hp bs bo out r:YBw p ->mapped s ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->Ypj s hp bo out bs r ->Yn s hp -> (forall b n,YF8 bs r b n ->YU b n buf 64) ->evaluate(p,s)=(None,t) ->locals t=locals s/\Yn t hp/\Ypj t hp bo out bs r.
Proof.
intros Piece M K Fit Row H Apart Run.
destruct(YMe s t buf p Piece(proj1 M)K Fit Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall b n a,YF8 bs r b n ->YA b n a ->memory t a=memory s a).
{ intros b n a Region[Low End];specialize(Apart b n Region);unfold YU in Apart;apply Around;lia. }
assert(Linked:Ybj t hp r).
{ pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Row))))))as(L&W&Wide&C).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yl6 s t hp hp _ _ _(table_lanes r)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n a Seg Cell;exact(Keep b n a(or_intror Seg)Cell). }
split;[exact Loc|split;[unfold Yn;now rewrite Same| ]].
destruct Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Dis).
split;[now rewrite Same|split;[split;[now rewrite Dom|unfold Yj in*;rewrite(Keep bs 80 _(or_introl(conj eq_refl eq_refl)));[exact Old|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[exact BL|split;[exact BH|split;[exact Lo|split;[exact Linked|auto]]]].
Qed.
Definition Ygzb {F} hp bs bo out r(s:state 64 F):=Yn s hp/\Ypj s hp bo out bs r.
Lemma Ygzc {F} hp bs bo out r(s t:state 64 F):Yl t=Yl s ->Ygzb hp bs bo out r s ->Ygzb hp bs bo out r t.
Proof.
intros Frame(H&R);split;[change(Yn(Yl t)hp);now rewrite Frame|exact(Y8w s t hp bo out bs r Frame R)].
Qed.
Section Cached.
Context {F:Type}(initial:state 64 F)(en:state 64 F)(h0 buf addr hp bs bo out ws:word 64)(r ix item:table_instance)(owns:word 64->N->Prop)(lower:N).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial index_body en.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YU b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Hypothesis Apart:forall b n,YF8 bs r b n ->YU b n buf 64.
Hypothesis CacheBuf:forall b n,YY9 ws item b n ->YU b n buf 64.
Hypothesis Al:aligned 3 hp.
Hypothesis Range:w2n h0<=w2n hp<=w2n Yy.
Hypothesis Width:Yav ix=60.
Hypothesis Sep:Yau(Yu5 owns buf)ix.
Hypothesis Getter:forall getter(mid:state 64 F)val,reached index_body en Yp1 getter ->Ygzb hp bs bo out r getter ->Ya getter(strlit "addr")addr ->FLOOKUP(globals getter)(Yaf true)=Some(ValWord(Yq ix)) ->YaC getter hp ix ->YbY getter hp ws item ->evaluate(Yp1,getter)=(Some(panSem.Return val),mid) ->lower<=clock mid ->YerO ix h0 buf owns mid/\Ycd owns getter mid.
Definition Ygzd(s:state 64 F):=Ygzb hp bs bo out r s/\Ya s(strlit "addr")addr/\Ya s(strlit "kb")buf/\ FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) /\YaC s hp ix/\YbY s hp ws item.
Definition Ygze p:=forall(s t:state 64 F)rv,reached index_body en p s ->Ygzd s ->evaluate(p,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YerO ix h0 buf owns t/\Ycd owns s t.
Lemma Ygzf s:Ygzd s ->YerO ix h0 buf owns s.
Proof.
intros((H&_) &_&_&G&Ready&_);exists hp,ix;exact(conj H(conj Al(conj Range(conj G(conj Width(conj Ready(conj Sep(conj eq_refl(or_introl eq_refl))))))))).
Qed.
Lemma Ygzg:w2n buf+64<=dimword 64.
Proof. pose proof(w2n_lt h0);lia. Qed.
Lemma Ygzh p s:reached index_body en p s ->mapped s.
Proof. intro At;exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At)). Qed.
Lemma Ygzi p q:YBw p ->falls_through p=true ->Ygze q ->Ygze(Seq p q).
Proof.
intros Piece Fall Next s t rv At(Idx&A&K&G&Ready&WC)Run Time.
pose proof(Ygzh _ _ At)as Ms.
destruct(YaE _ _ _ _ _ Fall Run)as(u&Put&Tail).
destruct Idx as(H&Row).
destruct(Ygza s u p buf hp bs bo out r Piece Ms K Ygzg Row H Apart Put)as(Loc&Hu&Ru).
destruct(YMe s u buf p Piece(proj1 Ms)K Ygzg Put)as(_&Around).
assert(Same:forall k,FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ s u _(proj1 Ms)Put).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Put)as(Dom&_&Byte&_).
assert(ReadyU:YaC u hp ix).
{ destruct Ready as(L&W&Wide&C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s u hp hp _ _ _(table_lanes ix)_ C(N.le_refl _)W eq_refl Dom Byte).
intros b n cell Seg Cell;apply Around.
pose proof(Sep buf 64 b n(or_intror(conj eq_refl eq_refl))Seg)as Ap2;unfold YU,YA in*;lia. }
assert(WU:YbY u hp ws item).
{ apply(YeM1 s u hp hp ws item WC(N.le_refl _)Dom Byte(Same _)).
intros b n a Cc Cell;apply Around;pose proof(CacheBuf b n Cc)as Ap2;unfold YU,YA in*;lia. }
assert(Fu:Ygzd u).
{ split;[exact(conj Hu Ru)|split;[unfold Ya;rewrite Loc;exact A|split;[unfold Ya;rewrite Loc;exact K|split;[rewrite Same;exact G|split;[exact ReadyU|exact WU]]]]]. }
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))Fu Tail Time)as(Fin&Kept).
split;[exact Fin|intros b len a O Cell;rewrite(Kept b len a O Cell);apply Around].
pose proof(Away b len O)as Ap2;unfold YU,YA in*;lia.
Qed.
Lemma Ygzj:Ygze(Yrd true).
Proof.
intros s t rv At(Idx&A&K&G&Ready&WC)Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Men.
destruct(Ye4p true index_body en s t addr buf rv(proj1 Men)At A K Run)as(getter&mid&pre&last&val&GetAt&Entry&Arg&Get&PreAt&Back&Buffer&Tail&Exit&Cl&Lower).
destruct(Getter getter mid val GetAt(Ygzc hp bs bo out r s getter Entry Idx)Arg ltac:(change(FLOOKUP(globals(Yl getter))(Yaf true)=Some(ValWord(Yq ix)));rewrite Entry;exact G) (ready_frame s getter hp ix Entry Ready)(Yxv s getter hp ws item Entry WC)Get ltac:(lia))as(LiveMid&K1).
pose proof(YerQ initial index_body en h0 buf owns M Base Root Owned Away BufLow BufHigh BufAl Low ix)as LA.
destruct(LA pre last rv PreAt Buffer(YerP ix h0 buf owns mid pre Back LiveMid)Tail)as(Fin&K2).
split;[exact(YerP ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell.
rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(K2 b len a O Cell).
rewrite(f_equal(fun x=>memory x a)Back:memory pre a=memory mid a),(K1 b len a O Cell).
exact(f_equal(fun x=>memory x a)Entry).
Qed.
Lemma Ygzk retshape args g e:Ygze(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yrd true))).
Proof.
intros s t rv At Fs Run Time.
pose proof(Ygzh _ _ At)as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YwX(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Ye4r _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- split;[exact(YerP ix h0 buf owns s t(eq_trans Exit(eq_trans Hit Fr))(Ygzf s Fs))|].
intros b len a _ _;rewrite(f_equal(fun x=>memory x a)(eq_trans Exit Hit):memory t a=memory pre a);exact(Same a).
- destruct Fs as(Idx&A&K&G&Ready&WC).
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Fp:Ygzd pre).
{ split;[exact(Ygzc hp bs bo out r s pre Fr Idx)|split;[unfold Ya;rewrite Loc by discriminate;exact A|split;[unfold Ya;rewrite Loc by discriminate;exact K|split]]].
- change(FLOOKUP(globals(Yl pre))(Yaf true)=Some(ValWord(Yq ix)));rewrite Fr;exact G.
- split;[exact(ready_frame s pre hp ix Fr Ready)|exact(Yxv s pre hp ws item Fr WC)]. }
destruct(Ygzj pre last rv Visit Fp Body ltac:(lia))as(Fin&Kept).
split;[exact(YerP ix h0 buf owns last t Exit Fin)|].
intros b len a O Cell;rewrite(f_equal(fun x=>memory x a)Exit:memory t a=memory last a),(Kept b len a O Cell);exact(Same a).
Qed.
Theorem Ygzl t rv:Ygzd(set_var(strlit "kb")(ValWord buf)en) ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->YerO ix h0 buf owns t/\Ycd owns en t.
Proof.
intros Fx Key Run Time.
pose proof(reached_root index_body en)as At.
destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
change(FLOOKUP(globals en)Ybt=Some x)in Read;rewrite Key in Read;injection Read as<-.
assert(Ex:Yl t=Yl last)by(rewrite Final;reflexivity).
assert(Tl:lower<=clock last).
{ assert(Cl:clock t=clock last)by(rewrite Final;reflexivity);lia. }
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:Ygze q); [|destruct(P st last rv Visit Fx Tail Tl)as(Fin&Kept)]end.
- repeat first[solve[apply Ygzk]|apply Ygzi;[unfold YBw;auto 6|reflexivity|]].
- split;[exact(YerP ix h0 buf owns last t Ex Fin)|].
intros b len a O Cell;rewrite(f_equal(fun s=>memory s a)Ex:memory t a=memory last a),(Kept b len a O Cell);reflexivity.
Qed.
End Cached.
Theorem Ygzm input ctxt s0 k sys u v lower bs bo out hp r key rv h0 buf owns ix ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yp1 u ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypj u hp bo out bs r ->Yn u hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n h0<=w2n hp ->FLOOKUP(globals u)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC u hp ix ->Yau(Yu5 owns buf)ix -> (forall b n,YeLg owns buf ix b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n bs<=w2n b) ->Yau(YeLg owns buf ix)r ->sourceBase<=w2n ws ->YbY u hp ws item ->Yau(YeLg owns buf ix)item -> (forall b n,YY9 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YY9 ws item)r -> (forall before cache h,reached Yp1 u Ycs before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycs,before))) ->YbY before h ws item ->reached Ycs before YwA cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Ya u(strlit "addr")key ->evaluate(Yp1,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->YerO ix h0 buf owns v/\Ycd owns u v.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Low Name Width Ready Sep Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut.
destruct(YgzZ input ctxt s0 k sys u v lower bs bo out hp r key rv _ ws item D Sys At U Pr Row H Al Hi Floor Bounds Apart WsLow WC CacheSep CacheBounds CacheApart Entries A Run Cut)as((stop&Ptr&Ast&Span) &Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exists stop,ix;split;[exact Ptr|split;[exact Ast|split;[lia|]]].
split;[rewrite(Yap _ _(proj1 storage_index_global_closed)(Yp1,u)(proj1 Mu)(proj2 storage_index_global_closed)_ _ Run);exact Name|].
split;[exact Width|split;[|exact(conj Sep(conj eq_refl(or_introl eq_refl)))]].
destruct Ready as(L&W&Wide&C);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf3 u v hp stop _ _ _(table_lanes ix)_ C(proj1 Span)W eq_refl Dom Byte).
intros b n cell Seg Cell;exact(Keep b n cell(or_intror Seg)Cell).
- intros b n a O Cell;exact(Keep b n a(or_introl(or_introl O))Cell).
Qed.
  Theorem Ygzn input ctxt s0 k sys en t lower bs bo out hp r addr buf rv h0 owns ix ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypj en hp bo out bs r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybt=Some(ValWord buf) -> (forall b n,YF8 bs r b n ->YU b n buf 64) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0/\w2n bs<=w2n b) ->(forall b len,owns b len ->YU b len buf 64) ->88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n h0 ->aligned 3 buf ->sourceBase<=w2n h0 ->w2n h0<=w2n hp ->FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC en hp ix ->Yau(Yu5 owns buf)ix ->w2n bs<=w2n(Yq ix) ->Yau owns r ->Yau(YV ix)r ->sourceBase<=w2n ws ->YbY en hp ws item ->Yau(YeLg owns buf ix)item -> (forall b n,YY9 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YY9 ws item)r -> (forall b n,YY9 ws item b n ->YU b n buf 64) -> (forall before cache h,reached index_body en Ycs before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycs,before))) ->YbY before h ws item ->reached Ycs before YwA cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->YerO ix h0 buf owns t/\Ycd owns en t.
Proof.
intros D start Sys At U Pr Row H Al Hi Floor Addr Key Apart Owned Away BufLow BufBs BufHigh BufAl Low H0 Name Width Ready Sep IxBs ApOwns ApIx WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Qaw.Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
assert(Own':forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h0)by(intros b len O;specialize(Owned b len O);lia).
assert(Rng:w2n h0<=w2n hp<=w2n Yy)by lia.
eapply(Ygzl start en h0 buf addr hp bs bo out ws r ix item owns lower);try eassumption; [|split;[exact(Ygzc hp bs bo out r en(set_var(strlit "kb")(ValWord buf)en)eq_refl(conj H Row))|split;[|split;[|split;[|split]]]]].
- intros getter mid val GetAt(Hg&Rg)Arg NameG ReadyG WG Get Lower.
apply(Ygzm input ctxt s0 k sys getter mid lower bs bo out hp r addr val h0 buf owns ix ws item D Sys(reached_trans _ _ _ _ _ _ At GetAt)U Pr Rg Hg Al Hi Floor); [exact H0|exact NameG|exact Width|exact ReadyG|exact Sep| | |exact WsLow|exact WG|exact CacheSep|exact CacheBounds|exact CacheApart|intros before cache h Seen;exact(Entries before cache h(reached_trans _ _ _ _ _ _ GetAt Seen))|exact Arg|exact Get|exact Lower].
+intros b n[[O|(-> & ->)]|Seg].
*specialize(Owned b n O);lia.
*lia.
*pose proof ReadyG as(L&_&Wide&C).
destruct(YhH getter hp _ _ _ _ C L Wide b n Seg)as(B1&B2&B3).
pose proof(YQK getter hp ix ReadyG b n Seg);lia.
+intros b n c len[[O|(-> & ->)]|Seg]SegR.
*exact(ApOwns b n c len O SegR).
*pose proof(Apart c len(or_intror SegR))as Ap2;unfold YU in*;lia.
*exact(ApIx b n c len Seg SegR).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity].
- exact Name.
- exact(ready_frame en _ hp ix eq_refl Ready).
- exact(Yxv en _ hp ws item eq_refl WC).
Qed.
End Qbol.
Module Qbom.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qag QU Qqa Qft Qaa QaK QQ Qab Qg9 QXd Qas3 QasK QrW QN Qar Qau Qjc Qh8 QayG QaT QaYQ Qae Qa7 QgQ Qcy Qas4 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import alignment.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
  Theorem Ygzo {F}(s t:state 64 F)hp bs bo out r key value ret:Ypj s hp bo out bs r ->YaC s hp r ->w2n bs+80<=w2n(Yq r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->YJ2 hp r key ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypj t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported T K V Run.
pose proof Row as(Bs& (D&Old) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
destruct(YHv(w2n hp)s t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run Logic.I)as(stop&Ptr&Grow).
destruct(Y0r s t _ M(ex_intro _ hp(conj H Al))Run Logic.I)as(h&P&A).
rewrite Ptr in P;injection P as<-.
pose proof(Yap(strlit "bs")_(proj2(proj2 fresh_call_visible)) (Yh guestFn_htab_set,s) (proj1 M)eq_refl _ _ Run)as Name.
assert(Slot:Yao t bs 72(Yq r)).
{ split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
unfold Yj;rewrite<-Old;unfold Yj.
apply(Yk7 s t hp r key value ret Ready H Limit M T K V Run bs 80).
- exact BL.
- lia.
- exact BH.
- destruct Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
unfold YoF,YU;repeat split;left;lia.
- unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Fresh as(Base&W&Wide&Min&Ak&An&Ao&End&Shape).
set(tab:=Yq r)in*;set(a:=table_arrays_at r)in*;set(size:=Yav r)in*;set(stride:=table_stride r)in*.
destruct Shape as[(Lay&Head&Empty)|(pos&next&Ready0&Range&Twice)].
- destruct(YbWj s t tab(n2w 1)size stride(array_keys a)(array_nodes a)(array_order a)(n2w 0)(Yc9 a)(Word value)ret M T V Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G&Live).
assert(R:YaC t stop r).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact(N.le_trans _ _ _ End(proj1 Grow))|right]]]]].
exists(n2w 1),(n2w 2);split;[eapply YbcY;[change(1<=2*array_half a);lia|exact Live]|change(0<2<=2*array_half a/\2=2*1);lia]. }
exists stop,r;refine(conj Ptr(conj A(conj Grow(conj eq_refl(conj(or_introl eq_refl)_))))).
exact(Ye4E s t hp stop bs bo out r r Row(YaQ t stop r R)eq_refl eq_refl(proj1 Grow)Name Slot Bo Out(or_introl eq_refl)).
- set(P:=fun ks ns ord cap=>(ks=array_keys a/\ns=array_nodes a/\ord=array_order a/\cap=Yc9 a) \/ks=hp).
assert(Entry:YHX s hp tab size stride P).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;split;[left;repeat split;reflexivity|].
exact(conj Ready0(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End))))))). }
destruct(Yble s t tab hp key(Word value)ret size stride(table_lanes r)P Entry ltac:(intros;right;reflexivity)H Al Limit Base W eq_refl ltac:(intros ks ns ord cap p nx Rd[(-> & -> & -> & ->)| ->];[exact Supported|];destruct Supported as(Foot&Fit&_);exact(conj Foot(conj Fit(Ybl2 s tab hp ns ord p size stride cap key(proj1(proj1 Rd))Foot Fit))))M T K V Run)as(top&Pt&Align&Room&ks&ns&ord&half&p&nx&Origin&Rd&Count&Twice' &Min' &Ak' &An' &Ao' &End').
set(new:=Build_table_arrays ks ns ord half).
assert(R:YaC t top(YdN r new)).
{ split;[exact Base|split;[exact W|split;[exact Wide|]]];split;[exact Min'|split;[exact Ak'|split;[exact An'|split;[exact Ao'|split;[exact End'|right]]]]].
exists p,nx;auto. }
assert(Loc:YdN r new=r \/w2n hp<=w2n(array_keys(table_arrays_at(YdN r new)))).
{ destruct Origin as[(-> & -> & -> &Cap)| ->];[left|right;reflexivity].
assert(E:half=array_half a)by(change(2*half=2*array_half a)in Cap;lia);subst half;unfold new,a;destruct r as[addr bytes lanes arrays];destruct arrays;reflexivity. }
exists top,(YdN r new);refine(conj Pt(conj Align(conj Room(conj eq_refl(conj Loc _))))).
exact(Ye4E s t hp top bs bo out r _ Row(YaQ t top _ R)eq_refl eq_refl(proj1 Room)Name Slot Bo Out Loc).
Qed.
Theorem Ygzp {F}(s t:state 64 F)hp bs bo out r key ret:Ypj s hp bo out bs r ->YaC s hp r ->w2n bs+80<=w2n(Yq r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->YJ2 hp r key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypj t stop bo out bs q.
Proof.
intros Row Fresh Before Bo Out H Al Limit M Supported Key Run.
destruct(YpK s t bs(Yq r)ret(proj1 M) (proj1 Row) (proj1(proj2 Row))Run)as(en&fin&val&k&Entry&Exit&Name&T&K&V&SetRun).
unfold Ya in Name,Key;rewrite Key in Name;injection Name as<-.
pose proof(Y8w s en hp bo out bs r Entry Row)as RowEn.
pose proof(QayG.ready_frame s en hp r Entry Fresh)as LinkEn.
change(Yn(Yl s)hp)in H;change(mapped(Yl s))in M;rewrite<-Entry in H,M.
destruct(Ygzo en fin hp bs bo out r key(n2w 1)val RowEn LinkEn Before Bo Out H Al Limit M Supported T K V SetRun)as(stop&q&Ptr&A&Grow&Address&Place&Retained).
exists stop,q;split;[change(Yn(Yl t)stop);now rewrite Exit|split;[exact A|split;[exact Grow|]]].
split;[exact Address|];split;[exact Place|];exact(Y8w fin t stop bo out bs q Exit Retained).
Qed.
End Qbom.
Module Qbon.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbom Qbk Qzv Qci QZ QT Qag QU Qaw Qan Qaa Qah Qd6 Qa8 QgF Qey QQ QasH Qac Qai Qdh Qyj Q6B Qaf Qgq Qaq QJ Qab Qcv QXd Qas3 QasK Qcr Qoq QY QMw QVq Qbi QaL QaQ QN Qar Qau QG Qb6b Qlr QayG QasI Qae Qa7 QbA Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Lemma reached_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YFb;eassumption]]. Qed.
Theorem Ygzq input ctxt s0 k sys en last lower bs bo out hp r rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycs en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypj en hp bo out bs r ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->w2n bs+80<=w2n(Yq r) ->YFF en(YF8 bs r) ->evaluate(Ycs,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->exists next,Yn last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ Ypj last next bo out bs r.
Proof.
intros D start Sys Here U P Row Hp Al Hi Floor Before Sites Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Row as(Bs& (SlotD&SlotV) &BL&BH&Lo&Ready&Stride&Outside&Miss&Sep).
assert(Old:forall b n a,YF8 bs r b n ->YA b n a ->w2n bs<=w2n a ->memory last a=memory en a).
{ intros b n a Region Cell Low;apply(storage_suffix_word input ctxt s0 k sys en last rv bs hp a lower(YF8 bs r)D Sys Here U P Hp Hi Bs Floor Low);[|exact Sites|exact Run|exact Time].
exists b,n;split;[exact Region|split;[exact Cell|]];destruct Region as[(-> & ->)|Seg];[lia|].
destruct Ready as(L&Width&Wide&Content);exact(YcF en hp _ _ _ _ Content L Wide b n Seg). }
destruct(YhV Ycs en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgD en).
{ exists hp;split;[exact Hp|unfold Yuj;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(Ycs,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(New:Ybj last next r).
{ pose proof Ready as(B0&W0&S0&C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(Yl6 en last hp next _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b n a Seg[Low End];destruct Ready as(L&Width&Wide&Content).
destruct(YcF en hp _ _ _ _ Content L Wide b n Seg)as(_&_&Fit).
apply(Old b n a(or_intror Seg)(conj Low End)). destruct Content as(_&_&_&_&_&pos&nx&live&slots& ((Header&Nodes&Order) &Keys&Ends&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
exists next;split;[exact H|split;[exact Align|split;[exact Span|]]].
split;[rewrite(Yap _ _(proj1 Qdh.block_pointer_after_init) (Ycs,en)C eq_refl _ _ Run);exact Bs|].
split;[split;[now rewrite Dom|unfold Yj in*;rewrite(Old bs 80 _(or_introl(conj eq_refl eq_refl)));[exact SlotV|unfold YA|];rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|].
split;[exact BL|split;[lia|split;[exact Lo|split;[exact New|auto]]]].
Qed.
Theorem Ygzr input ctxt s0 k sys s t lower bs bo out hp r key rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_pre_tx_storage)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypj s hp bo out bs r ->YaC s hp r ->w2n bs+80<=w2n(Yq r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->YJ2 hp r key -> (forall before mid q,reached(Yh guestFn_get_pre_tx_storage)s Ycs before ->Ypj before mid bo out bs q ->Yq q=Yq r ->YFF before(YF8 bs q)) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypj t stop bo out bs q.
Proof.
intros D start Sys At U P Row Link Before Bo Out H Al Hi Floor Key Cache A Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Ydz7(Yh guestFn_get_pre_tx_storage)s s t key rv(reached_root _ _) (proj1 Ms)A Run)as[Frame|(en&fin&before&last&val&Visit&Entry&Addr&Mark&Back&_&Reach&Read&Exit)].
- exists hp,r;split;[change(Yn(Yl t)hp);now rewrite Frame|split;[exact Al|split;[lia|split;[reflexivity|]]]].
split;[now left|];exact(Y8w s t hp bo out bs r Frame Row).
- pose proof(Y8w s en hp bo out bs r Entry Row)as RowEn.
pose proof(QayG.ready_frame s en hp r Entry Link)as LinkEn.
change(Yn(Yl s)hp)in H;change(mapped(Yl s))in Ms;rewrite<-Entry in H,Ms.
destruct(Ygzp en fin hp bs bo out r key val RowEn LinkEn Before Bo Out H Al Hi Ms Key Addr Mark)as(mid&q&Ptr&Am&Span&Address&Loc&Kept).
pose proof(Y8w fin before mid bo out bs q Back Kept)as Ready.
change(Yn(Yl fin)mid)in Ptr;rewrite<-Back in Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Site.
assert(End:lower<=clock last).
{ assert(C:clock(snd(evaluate((Yh guestFn_get_pre_tx_storage),s)))<=clock(snd(evaluate(Ycs,before)))).
{ exact(reached_return_clock _ _ _ _ Reach). }
change(evaluate((Yh guestFn_get_pre_tx_storage),s)=(Some(panSem.Return rv),t))in Run;rewrite Run,Read in C;cbn in C;lia. }
destruct(Ygzq input ctxt s0 k sys before last lower bs bo out mid q rv D Sys Site U P Ready Ptr Am(proj2 Span)Floor ltac:(now rewrite Address) (Cache before mid q Reach Ready Address)Read End)as(stop&HP&Align&Bound&R).
exists stop,q;split;[change(Yn(Yl t)stop);now rewrite Exit|split;[exact Align|split;[lia|split;[exact Address|]]]].
split;[exact Loc|];exact(Y8w last t stop bo out bs q Exit R).
Qed.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import panLang.
Theorem Ygzs {F}(initial s t:state 64 F)hp buf ret bs tx msg fence first region X bo out r:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yhz s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->Ya s(strlit "kb")buf -> (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall b n,X b n ->YU b n buf 64) ->YBc s hp buf X ->YZ s bs tx msg fence first region ->YjX s bs tx msg region X ->Ypj s hp bo out bs r ->evaluate(Yhz,s)=(Some(panSem.Return ret),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Ypj t top bo out bs r.
Proof.
intros M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Row Run.
destruct(YewO initial s t hp buf ret bs tx msg fence first region X M Base Root H Al Limit Low Buf End Align K Bounds Away Live Tables Cover Run)as((top&Pt&AlT&Span&Ix) &Runtime&Words).
destruct(YAc s bs tx msg fence first hp region Tables H)as(os&fs&ws&B&T&W&Group&_).
assert(Keep:forall a,YiD bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H B T W Group a C)as(p&len&R&Cell);exact(Words p len a R Cell). }
destruct Row as(Bs& (D&Old) &BL&BH&Lo&R&Str&Outside&Miss&Sep).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ B Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj s bs 72=Word(Yq q))in Field.
assert(q=r)by(apply(Ya8 s hp hp q r(proj1(proj1 Group q J))R);congruence);subst q.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:Ybj t top r).
{ destruct R as(B0&W0&S0&C0).
split;[exact B0|split;[exact W0|split;[exact S0|]]].
apply(Yl6 s t hp top _ _ _(table_lanes r)_ C0(proj1 Span)W0 eq_refl Dom Byte).
intros b len a Seg Cell;apply Keep;right;right;right;exists r,b,len;auto. }
exists top;refine(conj Pt(conj AlT(conj Span _))).
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BLt&Tx&Fence&After&Bound&BsT&_).
refine(conj BsT(conj(conj _ _) (conj BL(conj _(conj Lo(conj L(conj Str(conj Outside(conj Miss Sep))))))))).
- rewrite Dom;exact D.
- unfold Yj in Old|-*;rewrite Keep;[exact Old|left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- lia.
Qed.
End Qbon.
Module Qboo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qbon Qbol Qbk Qzv Qew Qat QZ QT QU Qaw QbS Qan Qaa Qah Qb7k QgI Qb7l Qb6Y QboJ QboW QQ QKI QasH Qac Qai QbC Q6B QJ QaW Qab Qcv Q4N Qfi Qas3 QasQ QY QMw QaQ QN Qar Qau QG QboU QboV Qlr Qb8K QasI Qae Qa7 QbA Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Ygzt input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(builder_index_body true)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypj s hp bo out bs r ->w2n bs+80<=w2n(Yq r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->YnD s tx addr ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybt=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,YF8 bs r b n ->YU b n buf 64) -> (forall before mid q,reached(builder_index_body true)s Ycs before ->Ypj before mid bo out bs q ->Yq q=Yq r ->YFF before(YF8 bs q)) ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->YbG s msg ->Ya s(strlit "key")slot -> (forall g z v,reached(builder_index_body true)s(YTz true)g ->Ya g(strlit "addr")addr ->Tables g ->YbG g msg ->YnD g tx addr ->evaluate(YTz true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) -> (forall pre mid,reached(builder_index_body true)s(YhT true)pre ->Tables pre ->Yn pre mid ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n mid) /\(forall b n,X b n ->YU b n buf 64) /\YBc pre mid buf X/\YZ pre bs tx msg fence first region/\YjX pre bs tx msg region X) ->evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypj t stop bo out bs q/\(q=r \/Yez8 t q).
Proof.
intros region Tables D start Sys At U Pair Row Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>Ygzb hp bs bo out r u/\Tables u/\YbG u msg/\YnD u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,Yn u h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\Ypj u h bo out bs q/\(q=r \/Yez8 u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Pre:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(Ir&Tu&Su&Xu);exact(conj(Ygzc hp bs bo out r u v E Ir)(conj(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(YnJ u v msg E Su)(YgzP u v tx addr E Xu)))). }
assert(Post:forall u v,Yl v=Yl u ->Q u ->Q v).
{ intros u v E(h&q&Ph&Ah&Span&Eq&Loc&R&Choice);destruct(Ygzc h bs bo out q u v E(conj Ph R))as(Hv&Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Rv _))))));destruct Choice as[X|Y];[now left|right;exact(Yez9 u v q E Y)]. }
apply(Post(Yl t)t(eq_sym(Id t))).
refine(YgzO s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot(Pre s _(Id s)(conj(conj H Row)(conj Ts(conj Sep KeyS))))Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha&Ra) &Ta&Sa&Xa).
destruct(Ygza a b p buf hp bs bo out r Piece Ma K Fit Ra Ha Apart Ev)as(Loc&Hb&Rb).
destruct(Yexy a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb&_&Words).
assert(Buf:region buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(YgzQ a b bs tx msg fence first region buf addr(proj1 Ta)Buf High Xa(proj1(evaluate_invariants _ _ _ _ Ev))Words)as Xb.
split;[exact Loc|apply(Pre b _(Id b));exact(conj(conj Hb Rb)(conj Tb(conj(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u((Hu&Ru) &_);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Ru(or_introl eq_refl))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(YgzK(builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g&mid&pre&z&val&G&Fg&Ag&Kg&Get&Site&Fp&Bp&Ap&Sp&Alloc&Exit&Cl&Lower).
destruct(Pre(Yl a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg&Rg) &Tg&Sg&Xg).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
assert(Lg:YaC g hp r).
{ destruct Tg as(_&h0&pts&recs&zs&os&fs&ac&P0&_&Bl&_&Gr&Strong&_).
assert(h0=hp)by(unfold Yn in P0,Hg;rewrite Hg in P0;now injection P0);subst h0.
destruct(Ybo g bs _ _ YaJ Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field0) &_).
assert(J:List.In q os)by(rewrite Eq;apply in_elt).
change(Yj g bs 72=Word(Yq q))in Field0.
assert(q=r)by(apply(Ya8 g hp hp q r(proj1(proj1 Gr q(in_or_app _ _ _(or_introl J))))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))));pose proof(proj2(proj1(proj2 Rg)));congruence).
subst q;exact(Strong r(in_or_app _ _ _(or_introl J))(or_introl J)). }
pose proof Xg as(outer&Field&Indexed).
pose proof(Ygz6 g bs tx msg fence first hp region outer addr r(proj1 Tg)Hg Field Indexed(proj1(proj2 Rg))(proj1(proj2(proj2(proj2(proj2(proj2 Rg)))))))as Resident.
destruct(Ygzr input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))as(h&q&Hm&Am&Span&Eq&Loc&Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(YrX mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(Ygzc h bs bo out q mid pre Fp(conj Hm Rm))as(Hp&Rp).
destruct(Fresh pre h Site Tp Hp)as(X&Bounds&Aside&Live&Tables0&Cover).
destruct(Ygzs start pre z h buf v bs tx msg fence first region X bo out q M(Qaw.Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover Rp Alloc)as(top&Pt&AlT&Grow&Rt).
pose proof(YezA start pre z h buf v bs tx msg fence first region X q M(Qaw.Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover(proj1(proj2(proj2(proj2(proj2(proj2 Rp))))))(proj2(proj1(proj2 Rp)))Alloc)as NewSep.
apply(Post z(Yl b)(eq_trans(Id b)Exit));exists top,q;refine(conj Pt(conj AlT(conj _(conj Eq(conj Loc(conj Rt(or_intror NewSep)))))));lia.
Qed.
End Qboo.
Module Qbop.
Import QbC QaC Qar QaW Qai Qaa.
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
Import QQ QY Qgj QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa Qac QgU Qan QbX Qab Qau Qfq Qa7 Qar.
Import alignment.
Import QbC QcQ.
Import alignment.
Import Qas3 QcI QasI QasH Q6B QjH Qgq QKI Qzv QasP Qew QasQ QaQ QMw Qlr QbS QgI Qbog QasO QboV QboU Qfi Q4N Qb6Y Qb7k Qb7l Qat QaC QboW QboJ QboZ Qb8K.
Theorem Ygzu input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first out hp r addr slot rv:let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first region in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(builder_index_body true)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ypj s hp bo out bs r ->YaR s hp r ->w2n bs+80<=w2n(Yq r) ->w2n bo+72<=w2n hp ->w2n out+48<=w2n hp ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->YnD s tx addr ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybt=Some(ValWord buf) ->w2n buf+64<=dimword 64 ->(forall b n,YF8 bs r b n ->YU b n buf 64) -> (forall before mid q,reached(builder_index_body true)s Ycs before ->Ypj before mid bo out bs q ->Yq q=Yq r ->YFF before(YF8 bs q)) ->sourceBase<=w2n hp ->88<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->YbG s msg ->Ya s(strlit "key")slot -> (forall g z v,reached(builder_index_body true)s(YTz true)g ->Ya g(strlit "addr")addr ->Tables g ->YbG g msg ->YnD g tx addr ->evaluate(YTz true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z) -> (forall pre mid,reached(builder_index_body true)s(YhT true)pre ->Tables pre ->Yn pre mid ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n mid) /\(forall b n,X b n ->YU b n buf 64) /\YBc pre mid buf X/\YZ pre bs tx msg fence first region/\YjX pre bs tx msg region X) ->evaluate(builder_index_body true,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop q,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaR t stop q/\Ypj t stop bo out bs q/\(q=r \/Yez8 t q).
Proof.
intros region Tables D start Sys At U Pair Row Link Before Bo Out H Al Hi Floor KeyS Addr KB Fit Apart Cache HpLow BufLow BufEnd BufAl Low High Ts Sep Slot Getter Fresh Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root;pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun u=>Ye4s hp bs bo out r u/\Tables u/\YbG u msg/\YnD u tx addr).
set(Q:=fun u:state 64 HostMemory.HostMemory=>exists h q,Yn u h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\Yq q=Yq r/\(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) /\YaR u h q/\Ypj u h bo out bs q/\(q=r \/Yez8 u q)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Pre:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(Ir&Tu&Su&Xu);exact(conj(Ye4t hp bs bo out r u v E Ir)(conj(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Tu)(conj(YnJ u v msg E Su)(YgzP u v tx addr E Xu)))). }
assert(Post:forall u v,Yl v=Yl u ->Q u ->Q v).
{ intros u v E(h&q&Ph&Ah&Span&Eq&Loc&L&R&Choice);destruct(Ye4t h bs bo out q u v E(conj Ph(conj L R)))as(Hv&Lv&Rv);exists h,q;refine(conj Hv(conj Ah(conj Span(conj Eq(conj Loc(conj Lv(conj Rv _)))))));destruct Choice as[X|Y];[now left|right;exact(Yez9 u v q E Y)]. }
apply(Post(Yl t)t(eq_sym(Id t))).
refine(YgzO s buf addr slot P Q Ms _ _ _ t rv KB Addr Slot(Pre s _(Id s)(conj(conj H(conj Link Row))(conj Ts(conj Sep KeyS))))Run).
- intros p a b Piece Reach K Ev Pa;pose proof(path_mapped _ _ _ _ Ms Reach)as Ma.
destruct(Pre _ a(eq_sym(Id a))Pa)as((Ha&La&Ra) &Ta&Sa&Xa).
destruct(Ye4q a b p buf hp bs bo out r Piece Ma K Fit Ra La Ha Apart Ev)as(Loc&Hb&Lb&Rb).
destruct(Yexy a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Ev)as(Tb&_&Words).
assert(Buf:region buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
pose proof(YgzQ a b bs tx msg fence first region buf addr(proj1 Ta)Buf High Xa(proj1(evaluate_invariants _ _ _ _ Ev))Words)as Xb.
split;[exact Loc|apply(Pre b _(Id b));exact(conj(conj Hb(conj Lb Rb))(conj Tb(conj(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Low High Ta Sa Ev)Xb)))].
- intros u((Hu&Lu&Ru) &_);exists hp,r;exact(conj Hu(conj Al(conj(conj(N.le_refl _)Hi)(conj eq_refl(conj(or_introl eq_refl)(conj Lu(conj Ru(or_introl eq_refl)))))))).
- intros a b v Reach K A Sl Pa Ev.
destruct(YgzK(builder_index_body true)s a b addr slot buf v(proj1 Ms)Reach A Sl K Ev)as(g&mid&pre&z&val&G&Fg&Ag&Kg&Get&Site&Fp&Bp&Ap&Sp&Alloc&Exit&Cl&Lower).
destruct(Pre(Yl a)g(eq_trans Fg(eq_sym(Id a)))Pa)as((Hg&Lg&Rg) &Tg&Sg&Xg).
pose proof(YaP _ _ _ _ Reach)as End;rewrite Run,Ev in End;cbn[snd]in End.
pose proof Xg as(outer&Field&Indexed).
pose proof(Ygz6 g bs tx msg fence first hp region outer addr r(proj1 Tg)Hg Field Indexed(proj1(proj2 Rg))(proj1 Lg))as Resident.
destruct(YgzS input ctxt s0 k sys g mid lower bs bo out hp r addr val D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Rg Lg Before Bo Out Hg Al Hi Floor Resident(fun before h q V=>Cache before h q(reached_trans _ _ _ _ _ _ G V))Ag Get ltac:(lia))as(h&q&Hm&Am&Span&Eq&Loc&Lm&Rm).
pose proof(Getter g mid val G Ag Tg Sg Xg Get ltac:(lia))as Tm.
pose proof(YrX mid pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fp Tm)as Tp.
destruct(Ye4t h bs bo out q mid pre Fp(conj Hm(conj Lm Rm)))as(Hp&Lp&Rp).
destruct(Fresh pre h Site Tp Hp)as(X&Bounds&Aside&Live&Tables0&Cover).
destruct(YgzY start pre z h buf v bs tx msg fence first region X bo out q M(Qaw.Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover Rp Lp Alloc)as(top&Pt&AlT&Grow&Lt&Rt).
pose proof(YezA start pre z h buf v bs tx msg fence first region X q M(Qaw.Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Root Site)Hp Am(proj2 Span)ltac:(lia)BufLow ltac:(lia)BufAl Bp Bounds Aside Live Tables0 Cover(proj1 Lp)(proj2(proj1(proj2 Rp)))Alloc)as NewSep.
apply(Post z(Yl b)(eq_trans(Id b)Exit));exists top,q;refine(conj Pt(conj AlT(conj _(conj Eq(conj Loc(conj Lt(conj Rt(or_intror NewSep))))))));lia.
Qed.
End Qbop.
Module Qboq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qks Qeh Qdr QFs Qab QQ Qau Qa7 Qb7Z QDN Qae Qar QBq.
Open Scope N_scope.
Theorem Ygzv {F}(s t:state 64 F)hp top dir parts records zones ix next:YcV s hp dir parts records zones ->Yrt s hp parts records zones ix ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b len,YeE s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->YaC t top next ->Yq next=Yq ix -> (next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->exists more,YcV t top dir more records zones/\Yrt t top more records zones next.
Proof.
intros D(Ri&Protect)M Dom Byte H Grow Name Keep Rn Addr Rel.
pose proof D as(Ptr&_&_&Bounds&_&Lists).
pose proof(Yexd s t hp top(YV ix)ix next Ptr H Rn Addr Rel(fun _ _ S=>S))as Pieces.
set(more:=if N.leb(w2n hp+24)(w2n top)then Yqg parts hp top else parts).
assert(Shape:more=parts \/(more=Yqg parts hp top/\w2n hp+24<=w2n top)).
{ unfold more;destruct(N.leb_spec(w2n hp+24)(w2n top));auto. }
exists more;split;[exact(Yp0 s t hp top dir parts more records zones D M Dom Byte H Grow Shape Name Keep)|split;[exact Rn|]].
intros b len Seg;destruct(Pieces b len Seg)as[Old|(Min&Wide&Start&End)].
- destruct(Protect b len Old)as((p&width&InP&L&U) &Away);split;[exists p,width;split;[unfold more;destruct(_<=? _);[now left|exact InP]|auto]|exact Away].
- specialize(Start hp Ptr);specialize(End top H).
assert(B:w2n hp+24<=w2n top)by lia;apply N.leb_le in B.
split;[exists hp,(w2n top-w2n hp);split;[unfold more;rewrite B;right;auto|lia]|].
split;[intros ad A;left;destruct(catalog_records _ _ _ _ _ Lists ad A)as(q&k&J&L&U);pose proof(Bounds q k J);lia|].
intros ad k q width A Z;left;pose proof(catalog_limit _ _ _ _ _ Lists ad k q width A Z);lia.
Qed.
End Qboq.
Module Qbor.
Import Base.
Import words.
Import panSem.
Import QaL Qau QaP Qa7.
Open Scope N_scope.
Lemma Ygzw {F}(s:state 64 F)(hp:word 64)top r q(X:word 64->N->Prop):Ybj s top q ->Yq q=Yq r -> (q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) -> (forall b len,X b len ->w2n b+len<=w2n hp) ->Yau X r ->Yau X q.
Proof.
intros R Address[->|Low]Below Old;[exact Old|].
destruct R as(_&_&_&_&_&_&_&_&pos&next&ls&free&Lay&_).
destruct Lay as((_&Nodes&Ord) &Keys&Ends&_).
intros b len c k Own Seg;specialize(Below b len Own).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- rewrite Address;apply(Old b len _ _ Own);left;auto.
- left;lia.
- left;lia.
- left;lia.
Qed.
End Qbor.
Module QCr.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qas3 QaP Qcv Qbor Qa7 Qae QbW Qcy Qau Qar.
Open Scope N_scope.
Definition YlS {F}(s:state 64 F)bs bo buf(extra:word 64->N->Prop) :=forall hp r ix,Yn s hp ->Ypj s hp bo bo bs r ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix.
Lemma Ygzx {F}(t:state 64 F)bs bo buf(X:word 64->N->Prop) (hp top:word 64)r q ix next: (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) -> (forall b len,X b len ->YU b len buf 64) ->Yau X r ->Yau X ix ->Yn t top ->w2n hp<=w2n top ->Ypj t top bo bo bs q ->FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq next)) ->YaC t top next ->Yq q=Yq r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->Yq next=Yq ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->YlS t bs bo buf X.
Proof.
intros Bound Buf ReadApart IndexApart Top Rise ReadQ Next ReadyNext QAddr QMove IAddr IMove.
assert(Below:forall b n,X b n ->w2n b+n<=w2n hp)by(intros b n K;exact(proj1(proj2(proj2(Bound b n K))))).
pose proof ReadQ as(_&Field&_&_&_&Rq&_).
intros h a b Ph Ra Nb Sb Rb.
assert(a=q).
{ destruct Ra as(_&Fa&_&_&_&A&_).
apply(Ya8 t h top a q A Rq);pose proof(proj2 Fa);pose proof(proj2 Field);congruence. }
subst a.
assert(b=next)by(apply(Ya8 t h top b next(YaQ t h b Rb)(YaQ t top next ReadyNext));rewrite Next in Nb;now injection Nb);subst b.
unfold Yn in Ph,Top;rewrite Top in Ph;injection Ph as<-.
split;[intros b len K;specialize(Bound b len K);lia|split;[exact Buf|split]].
- exact(Ygzw t hp top r q X Rq QAddr QMove Below ReadApart).
- exact(Ygzw t hp top ix next X(YaQ t top next ReadyNext)IAddr IMove Below IndexApart).
Qed.
Lemma Ygzy {F}(s:state 64 F)bs bo buf(X Y:word 64->N->Prop):YlS s bs bo buf X ->(forall b len,Y b len ->X b len) ->YlS s bs bo buf Y.
Proof.
intros Facts Sub h r ix H Ret Name W Ready;destruct(Facts h r ix H Ret Name W Ready)as(Bd&Buf&R&I).
split;[intros b len P;exact(Bd b len(Sub b len P))|split;[intros b len P;exact(Buf b len(Sub b len P))|split]].
- intros b len p k P Sg;exact(R b len p k(Sub b len P)Sg).
- intros b len p k P Sg;exact(I b len p k(Sub b len P)Sg).
Qed.
End QCr.
Module Qbos.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Import Qb8K QQf Qb8A Qbv QaL Qcv Qcy Qau QZ Qae QbW Qa7.
  Definition Ygzz {F}(en t:state 64 F)(buf:word 64):= (forall h0 h,Yn en h0 ->Yn t h ->w2n h0<=w2n h) /\ forall h ix,Yn t h ->FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq ix)) ->YaC t h ix ->exists h0 ref,Yn en h0/\FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq ref)) /\YaC en h0 ref/\ Yq ix=Yq ref/\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))) /\Yau(fun b len=>b=buf/\len=64)ix.
  Definition Yh00 {F}(t:state 64 F)bs:=forall h st r,Yn t h ->FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq st)) ->YaC t h st ->Ybj t h r ->Yq r=Y8(memory t)bs 72 ->builder_indices_apart r st.
Theorem Yh01 {F}(s t:state 64 F)bs hp top ix next old q:Yn s hp ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->YaC s hp ix ->Yj s bs 72=Word(Yq old) ->YaC s hp old ->FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq next)) ->YaC t top next ->Yq next=Yq ix ->(next=ix \/w2n hp<=w2n(array_keys(table_arrays_at next))) ->Yj t bs 72=Word(Yq q) ->Ybj t top q -> (q=old \/Yez8 t q) ->YsU s bs ->Yh00 t bs.
Proof.
intros P Nx Rx Read Rold Nt Rnext Loc Move Field Rq Class(Pair&Block).
assert(Identify:forall h st,FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq st)) ->YaC t h st ->st=next).
{ intros h st N R;apply(Ya8 t h top st next(YaQ t h st R)(YaQ t top next Rnext));rewrite Nt in N;now injection N. }
intros h st r H N Rs Rr Eq;rewrite(Identify h st N Rs).
change(Yq r=theWord(Yj t bs 72))in Eq;rewrite Field in Eq;cbn in Eq.
assert(r=q)by(exact(Ya8 t h top r q Rr Rq Eq));subst r.
destruct Class as[->|Apart];[|rewrite<-(Identify h st N Rs);exact(Apart h st H N Rs)].
apply Yeyh;apply(Yeyi s t hp top ix old next Rold Rnext Loc Move).
apply Yeyh;apply(Block hp ix old P Nx Rx Rold);change(Yq old=theWord(Yj s bs 72));now rewrite Read.
Qed.
End Qbos.
Module Qbot.
Import Qbol Qboo Qb7W Qb7Z QboO QboM QzB QboY QboW Qboa.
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
Import Qan QRE Qboc.
Open Scope N_scope.
Import alignment.
Import QeW Qju Qcy Qcv Qau QeV Qar Qfq Qae QaC QaT Qa7 QU QY QQ QT QJ QaP QbW QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT QU Qiq QQ Qac Qab QJ Qar Qae Qad.
Open Scope N_scope.
Import Qa7 QaQ Qa8 QayV Qyj Qag Qlr QMw Qzv QG.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QbS QaC QMw ProtectedGlobal Qac QRE Qfi QAg QgI Qb6b.
Import panLang.
Import QasI Qar6 Q6B QG Qan Qah QcR Qai QbOA QKI Qew QboE Qb6c Qlr QAg.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF Qb7T Qk3 QEo QAj Qlr Qcx QayE QeV QasI Qas3 QasH QayY QqH QtO QrE Qb7Z QwL Qb8N Qboi QayN.
Import Qb8O Qb8P QQf Qag.
Local Example storage_keeps_account_index_binding:forallb(Qag.entry_ok(Yaf false)YhK)(functions guestAst)=true/\keeps_key(Yaf false)YhK index_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qboq Qb4s Qb89 QCB QDm QFs QCr Qbos.
Theorem Yh02 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r readout(wanted:word 64->Prop):let kept:=YexV en hp dir registry R ks ns ord half parts records zones in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->Tables en ->YbG en msg -> (forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YA b n a) ->YnD en tx addr -> (forall u hp,reached index_body en Ycs u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFF u X/\YjX u bs tx msg owns X/\ Yxn u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a)) -> (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\YBc u hp buf X/\YjX u bs tx msg owns X/\ Yxn u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a)) ->Yfi X origin en hp registry R packet ->Ylr registry R records zones ->YcV en hp dir parts records zones ->sourceBase<=w2n dir ->accounts_at en hp dir(Yvi registry R X)(YFN registry)ks ns ord half ->Ypj en hp bo readout bs r ->w2n bs+80<=w2n(Yq r) ->w2n bo+72<=w2n hp ->w2n readout+48<=w2n hp ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs -> (forall b n,YF8 bs r b n ->YU b n buf 64) -> (forall before mid q,reached index_body en Ycs before ->Ypj before mid bo readout bs q ->Yq q=Yq r ->YFF before(YF8 bs q)) -> (forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) ->(forall b len,kept b len ->YU b len buf 64) ->88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->sourceBase<=w2n hp ->FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC en hp ix ->Yau(Yu5 kept buf)ix ->w2n bs<=w2n(Yq ix) ->Yau kept r ->Yau(YV ix)r ->sourceBase<=w2n ws ->YbY en hp ws item ->Yau(YeLg kept buf ix)item -> (forall b n,YY9 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YY9 ws item)r -> (forall b n,YY9 ws item b n ->YU b n buf 64) -> (forall before cache h,reached index_body en Ycs before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycs,before))) ->YbY before h ws item ->reached Ycs before YwA cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Ydf en bs tx buf arr msg owns X ->forall peers:word 64->N->Prop, (forall b len,YgzC en bs tx msg b len ->peers b len) -> (forall b len,peers b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) -> (forall b len,peers b len ->YU b len buf 64) ->Yau(Yu5 peers buf)ix ->Yau peers r ->Yau(YeLg peers buf ix)item ->YsU en bs ->YaC en hp r ->Yrt en hp parts records zones ix ->(forall b len,YV ix b len ->X b len) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Ydf t bs tx buf arr msg owns(Yg0 en t X) /\ YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms(Yg0 en t X)t dir packet) /\named_storage_index_covered t(Yg0 en t X) /\ YsU t bs/\Y2y t bs) /\YbG t msg/\(YmW en t tx wanted/\YQW en t tx/\Ycd peers en t/\YlS t bs bo buf peers/\Ygzz en t buf/\Yh00 t bs).
Proof.
intros kept owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Group Private Dir Db AT Row Before Bo Out H Pal Hi Floor Apart CacheRows Sizes Diff BufLow BufBs BufEnd BufAl HpLow Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Work peers Includes Bounds Buffer IxPeer RowPeer CachePeer Sep0 ReadyRow CI CoverIx Run Cut.
destruct(YgzW input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret wanted D Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut)as((Ts&Stable) &Obs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Men.
destruct(Ygzn input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp kept ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Sizes Diff BufLow BufBs BufEnd BufAl HpLow(N.le_refl _)Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Cut)as((top2&next&Ptr2&Al2&Grow2&Name2&Width2&Ready2&Apart2&Addr2&Origin2) &Keep2).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts")).
{ destruct Ts as(_&h&ps&rs&zs&os&fs&idx&P&Dt&_);rewrite(proj1(proj2 Dt)),(proj1(proj2 Dir));reflexivity. }
pose proof(YexZ X(Yg0 en t X)origin en t hp registry R packet dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet(w2n stop-w2n packet)msg fence first owns Group Private Dir Db Men AT(ex_intro _ top2(conj Ptr2(conj Al2 Grow2)))Keep2 Dom Byte Names Ts(fun h Ht=>Yexc en t hp h X H Ht))as Reg.
destruct(Ygzv en t hp top2 dir parts records zones ix next Dir CI Men Dom Byte Ptr2(proj1 Grow2)Names(fun b len Dp a C=>Keep2 b len a(or_intror Dp)C)Ready2 Addr2 Origin2)as(more&EndDir&CN).
assert(NextReg:=Yeyg t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yg0 en t X)top2 more records zones next Reg EndDir Name2 Width2 CN).
assert(NextCover:named_storage_index_covered t(Yg0 en t X)).
{ intros h other PH Ng Rg;assert(other=next)by(apply(Ya8 t h top2 other next(YaQ t h other Rg)(YaQ t top2 next Ready2));rewrite Name2 in Ng;now injection Ng).
subst other;exact(Yexd en t hp top2 X ix next H Ptr2 Ready2 Addr2 Origin2 CoverIx). }
pose proof(proj2(Ygzn input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp peers ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Bounds Buffer BufLow BufBs BufEnd BufAl HpLow(N.le_refl _)Id Width Ready IxPeer IxBs RowPeer Both WsLow WC CachePeer CacheBounds CacheApart CacheBuf Entries Run Cut))as AllPeerWords.
assert(PeerWords:Ycd(YezD en bs tx msg)en t)by(intros b len a Part W;exact(AllPeerWords b len a(Includes b len(or_introl Part))W)).
assert(OuterWords:YQW en t tx).
{ destruct(proj1 Init)as(_&_&_&_&_&_&_&_&Tx&_);exact(YgzD en t bs tx msg fence Tx(fun b len a Part W=>AllPeerWords b len a(Includes b len Part)W)). }
assert(Getter:forall g z v,reached index_body en(YTz true)g ->Ya g(strlit "addr")addr ->Tables g ->YbG g msg ->YnD g tx addr ->evaluate(YTz true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(YgzV input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Cache u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhT true)pre ->Tables pre ->Yn pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\YBc pre h buf Z/\YZ pre bs tx msg fence first owns/\YjX pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Fresh pre h Site Tb Ph)as(Z&B&Diff0&Live&C&Rest);exists Z;exact(conj B(conj Diff0(conj Live(conj(proj1 Tb)C)))). }
destruct(Ygzt input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first readout hp r addr slot ret D Sys At U Pair Row Before Bo Out H Pal Hi Floor Source A KB ltac:(pose proof(w2n_lt hp);lia)Apart CacheRows HpLow BufLow BufEnd BufAl BsHi BufHi Init Sep K Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Ret&Choice).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))as ReadyQ.
assert(TopEq:h=top2)by(unfold Yn in P,Ptr2;rewrite Ptr2 in P;now injection P);subst h.
destruct storage_keeps_account_index_binding as(Closed&AtKey).
assert(Orig:=YezF en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Init(Yap _ _ Closed(_,en)(proj1 Men)AtKey _ _ Run)PeerWords).
pose proof(YezG en t bs hp top2 ix next r q H Id Ready(proj2(proj1(proj2 Row)))ReadyRow Name2 Ready2 Addr2 Origin2(proj2(proj1(proj2 Ret)))ReadyQ Choice Orig Sep0)as SepT.
assert(Bound:Y2y t bs).
{ intros h' other P' N' R';assert(other=next)by(apply(Ya8 t h' top2 other next(YaQ t h' other R')(YaQ t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;rewrite Addr2;exact IxBs. }
assert(NextPeers:YlS t bs bo buf peers).
{ intros h a other Ph Ra N S G.
assert(h=top2)by(unfold Yn in Ph,Ptr2;rewrite Ptr2 in Ph;now injection Ph);subst h.
assert(a=q).
{ apply(Ya8 t top2 top2 a q(proj1(proj2(proj2(proj2(proj2(proj2 Ra))))))ReadyQ).
pose proof(proj2(proj1(proj2 Ra)));pose proof(proj2(proj1(proj2 Ret)));congruence. }
subst a;exact((Ygzx t bs bo buf peers hp top2 r q ix next Bounds Buffer RowPeer(fun b len p w C Sg=>IxPeer b len p w(or_introl C)Sg)Ptr2(proj1 Grow2)Ra Name2 Ready2 Eq Loc Addr2 Origin2)top2 q other Ptr2 Ra N S G). }
assert(Moved:Ygzz en t buf).
{ split.
{ intros h0 h P0 P';unfold Yn in P0,P',H,Ptr2;rewrite H in P0;rewrite Ptr2 in P';injection P0 as<-;injection P' as<-;exact(proj1 Grow2). }
intros h other P' N' R';assert(other=next)by(apply(Ya8 t h top2 other next(YaQ t h other R')(YaQ t top2 next Ready2));rewrite Name2 in N';now injection N').
subst other;exists hp,ix;refine(conj H(conj Id(conj Ready(conj Addr2(conj Origin2 _))))).
intros b len p w Bf Sg;exact(Apart2 b len p w(or_intror Bf)Sg). }
pose proof(Yh01 en t bs hp top2 ix next r q H Id Ready(proj2(proj1(proj2 Row)))ReadyRow Name2 Ready2 Addr2 Origin2(proj2(proj1(proj2 Ret)))ReadyQ Choice Sep0)as Row72.
refine(conj(conj _(conj NextReg(conj NextCover(conj SepT Bound))))(conj Stable(conj Obs(conj OuterWords(conj AllPeerWords(conj NextPeers(conj Moved Row72))))))).
apply(YezE en t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X hp r readout ret Men Run Init(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)Work PeerWords H Row);exists top2,q;auto.
Qed.
End Qbot.
Module Qbou.
Import QgY Qjj QaP.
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
Import QcD.
Open Scope N_scope.
Import alignment.
Import QeW Qju Qcy Qau QbC QeJ QcJ Qar Qfq Qae QaT Qa7 QT QJ QaK QaP QbW Qiq Qdr Qbk QbA Qeo Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QcD Qaa Qiq QbC Qab QJ Qar Qae.
Open Scope N_scope.
Import Qbk QbA Qa7 Qa8 QayV Qyj Qag Qzv.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qaa Qb6b.
Import panLang.
Import QbOA QboE Qb6c.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF Qb7T QAj Qas3 QayY QayN QqH QtO QrE Qb7j Qb7U Qb7V QboG Qeo QwL Qk3 QEo QCB QFs QeJ.
Theorem YWP {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:YdW en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X en dir packet) ->Ydf en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->exists origin registry R ks ns ord half parts records zones hp row st,let kept:=YexV en hp dir registry R ks ns ord half parts records zones in FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq st)) /\Yav st=60/\Yrt en hp parts records zones st/\ Yn en hp/\Yfi X origin en hp registry R packet/\Ylr registry R records zones/\ YcV en hp dir parts records zones/\sourceBase<=w2n dir/\accounts_at en hp dir(Yvi registry R X)(YFN registry)ks ns ord half/\ Yao en bs 72(Yq row) /\YaC en hp row/\Yav row=20/\table_stride row=24/\ YwS dir records zones(w2n bs) /\YcI parts records zones buf 64/\ Yau kept row/\Ypj en hp bo bo bs row/\w2n bs+80<=w2n(Yq row) /\ forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b/\YU b len buf 64.
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &st&Named&SizeSt&ProtectedSt) &IX) (_&Xbuf&Prefix&Index&_)Bound End BsLow BoLow BoFit.
destruct Accounts as(_&Addr&AC);destruct(YKo en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo en bs _ _ YaJ B Member)as(xs&row&ys&Eq&Slot&W&Str).
assert(Old:List.In row old)by(rewrite Eq;apply in_elt).
assert(InR:List.In row(old++fresh))by(apply in_or_app;auto).
pose proof(Strong row InR(or_introl Old))as RR.
assert(Lo:YwS dir records zones(w2n bs)).
{ destruct Floor as(D&Rec&Z);split;[lia|split;[intros ad A;specialize(Rec ad A);lia|intros ad k b size A J;specialize(Z ad k b size A J);lia]]. }
assert(Buf:YcI parts records zones buf 64)by(exact(proj1(proj2(proj2(proj2 Regions))))).
exists origin,registry,R,ks,ns,ord,half,parts,records,zones,hp,row,st;cbn zeta;split;[exact Named|split;[exact SizeSt|split;[exact ProtectedSt|]]].
refine(conj H(conj Group(conj Private(conj Dir(conj Addr(conj AT(conj Slot(conj RR(conj W(conj Str(conj Lo(conj Buf _)))))))))))).
split.
- intros b len p size Kept Piece.
exact(Y6w X origin en hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Index hp row H RR(or_introl(proj2 Slot))p size Piece)(Sep row InR p size Piece)b len Kept).
- set(regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Owned:regular bo 72)by(unfold regular,YdC,Ybz,journal_output_regions,YLV;auto 12).
assert(Pref:regular(n2w 88)(w2n bs+80-88))by(left;unfold Ybz;right;right;right;right;right;auto).
pose proof(proj2(proj1 G row InR))as Apart.
assert(Outside:YoF bo 72(Yq row)(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row))(Yc9(table_arrays_at row))(table_stride row)).
{ repeat split;apply(Apart bo 72 _ _ Owned);unfold YV,YIS,Yth;auto 8. }
pose proof Runtime as(h&os&fs&ws&HP&A&Max&BL&TL&MF&Fst&Limit0&Bs&_).
unfold Yn in HP,H;rewrite H in HP;injection HP as<-.
split.
+unfold Ypj;refine(conj Bs(conj Slot(conj BsLow(conj _(conj _(conj(YaQ en hp row RR)(conj Str(conj Outside(conj _ _)))))))));try lia.
*intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia.
*intros b len a Piece Cell E;subst a;pose proof(Apart bo 72 b len Owned Piece);unfold YA in Cell;rewrite Yo in Cell by lia;unfold YU in*;lia.
+split.
*pose proof(Apart(n2w 88)(w2n bs+80-88)(Yq row)88 Pref(or_introl(conj eq_refl eq_refl)))as Past;unfold YU in Past;change(w2n(n2w 88:word 64))with 88 in Past;pose proof(proj1 RR)as RowLow;change sourceBase with 2701131776 in RowLow;lia.
*intros b len Kept;destruct(YexW X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Kept)as(L&Size&Last).
refine(conj L(conj Size(conj Last(conj _ _)))).
-- exact(Yexx X origin en hp dir registry R ks ns ord half parts records zones packet(w2n bs)(w2n arr+128-88)Group AT Dir Lo Prefix ltac:(lia)b len Kept).
-- exact(Y6w X origin en hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xbuf Buf b len Kept).
Qed.
End Qbou.
Module Qbov.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qlr Qar QaT Qab QbW QaL Qae Qcv Qoq Qbh Qa0 Qbk Qau QZ Qbi Qb3X Qbv Qbos QzN.
  Definition YRX(bs tx:word 64)(rows:list table_instance)(b:word 64)(len:N):Prop:= (b=bs/\len=72) \/(b=tx/\len=72) \/exists q,List.In q rows/\YV q b len.
Lemma Yh03:forall spec,List.In spec block_rows ->record_offset spec+8<=72.
Proof. intros spec I;cbn[block_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate. Qed.
Lemma Yh04 {F}(s t:state 64 F)hu h bs tx rows:memaddrs t=memaddrs s ->be t=be s ->w2n hu<=w2n h ->Ycd(YRX bs tx rows)s t -> (forall r,List.In r rows ->Ybj s hu r) ->forall r,List.In r rows ->Ybj t h r.
Proof.
intros D Be Le Keep Rd r In;destruct(Rd r In)as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yl6 s t hu h _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In S))))C).
Qed.
  Theorem Yh05 {F}(s t:state 64 F)bs tx buf arr hu os0 r72 fs:memaddrs t=memaddrs s ->be t=be s ->Yn s hu ->List.Forall2(YaU s bs)block_rows os0 ->YaU s bs YaJ r72 ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r((os0++[r72])++fs) ->Ybj s hu r) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hu ->Ycd(YRX bs tx(os0++fs))s t ->Ygzz s t buf ->Yh00 t bs ->YjC s bs tx buf arr ->YjC t bs tx buf arr.
Proof.
intros D Be Hu Bl0 B72 Tr Rd BsBuf BufTx TxHu Keep(Grow&Moved)Row72 P h' old' fresh' ix H' B' T' R' G' I'.
destruct(Moved h' ix H' G' I')as(h0&ref&H0&G0&I0&Addr&Rel&Buf).
unfold Yn in H0,Hu;rewrite Hu in H0;injection H0 as<-.
assert(Bl:List.Forall2(YaU s bs)(block_rows++[YaJ])(os0++[r72]))by(apply List.Forall2_app;[exact Bl0|constructor;[exact B72|constructor]]).
destruct(P hu(os0++[r72])fs ref Hu Bl Tr Rd G0 I0)as(S1&S2&S3).
pose proof(Grow hu h' Hu H')as Le.
assert(Lift:forall b len,w2n b+len<=w2n hu ->(forall c k,YV ref c k ->YU b len c k) ->forall c k,YV ix c k ->YU b len c k).
{ intros b len E A c k S;destruct(Yeme t hu h' ref ix c k I' Addr Rel S)as[O|Hi];[exact(A c k O)|left;lia]. }
assert(Kept:forall r,List.In r(os0++fs) ->Ybj t h' r).
{ apply(Yh04 s t hu h' bs tx(os0++fs)D Be Le Keep).
intros r In;apply Rd;apply List.in_app_iff in In;apply List.in_app_iff;destruct In as[In|In];[left;apply List.in_app_iff;now left|now right]. }
assert(KeepRec:forall base,(base=bs \/base=tx) ->forall a,YA base 72 a ->memory t a=memory s a).
{ intros base[->| ->]a C;[exact(Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)|exact(Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)]. }
pose proof(w2n_lt buf);pose proof(w2n_lt hu).
assert(Bt:List.Forall2(YaU t bs)block_rows os0)by(exact(Y6a s t bs block_rows os0 72 D ltac:(lia)Yh03(KeepRec bs(or_introl eq_refl))Bl0)).
assert(Tt:List.Forall2(YaU t tx)tx_rows fs)by(exact(Y6a s t tx tx_rows fs 72 D ltac:(lia)YezK(KeepRec tx(or_intror eq_refl))Tr)).
destruct(List.Forall2_app_inv_l _ _ B')as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(Ytw t h' h' bs block_rows o1 os0 B1 Bt);[intros r I;apply R';apply List.in_app_iff;left;apply List.in_app_iff;now left|].
intros r I;apply Kept;apply List.in_app_iff;now left. }
assert(E2:fresh'=fs).
{ apply(Ytw t h' h' tx tx_rows fresh' fs T' Tt);[intros r I;apply R';apply List.in_app_iff;now right|].
intros r I;apply Kept;apply List.in_app_iff;now right. }
subst o1 fresh'.
split;[rewrite Addr;exact S1|split;[|exact Buf]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p&In&PS)]].
- apply(Lift(n2w 88)(w2n bs+80-88)ltac:(change(w2n(n2w 88:word 64))with 88;lia) (fun c k=>S2 _ _ c k(or_introl(conj eq_refl eq_refl)))c k Sg).
- apply(Lift tx 72 ltac:(lia) (fun c k=>S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl))))c k Sg).
- apply List.in_app_iff in In;destruct In as[In|In];[apply List.in_app_iff in In;destruct In as[In|[->|[]]]|].
+assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;now left).
destruct(Rd p Ip)as(L&W&Wide&Live).
destruct(YcF s hu _ _ _ _ Live L Wide b len PS)as(_&_&End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS)))))c k Sg).
+assert(At:Yq p=Y8(memory t)bs 72).
{ destruct Br as((_&Slot) &_);assert(O:record_offset YaJ=72)by(vm_compute;reflexivity).
rewrite O in Slot;change(Yq p=theWord(Yj t bs 72));rewrite Slot;reflexivity. }
assert(Ip:List.In p((os0++[p])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
exact(Row72 h' ix p H' G' I'(R' p Ip)At b len c k PS Sg).
+assert(Ip:List.In p((os0++[r72])++fs))by(apply List.in_app_iff;now right).
destruct(Rd p Ip)as(L&W&Wide&Live).
destruct(YcF s hu _ _ _ _ Live L Wide b len PS)as(_&_&End).
apply(Lift b len End(fun c k=>S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS)))))c k Sg).
Qed.
Import QaQ Qas3.
Lemma Yh06(os0 fs:list table_instance)r72 q:List.In q(os0++fs) ->List.In q((os0++[r72])++fs).
Proof. intros I;apply List.in_app_iff in I;apply List.in_app_iff;destruct I as[I|I];[left;apply List.in_app_iff;now left|now right]. Qed.
  Theorem Yh07 {F}(s:state 64 F)bs tx buf arr msg fence first owns bo:YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->owns tx 72 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YjC s bs tx buf arr ->exists hu os0 r72 fs,Yn s hu/\List.Forall2(YaU s bs)block_rows os0/\YaU s bs YaJ r72/\ List.Forall2(YaU s tx)tx_rows fs/\(forall r,List.In r((os0++[r72])++fs) ->Ybj s hu r) /\w2n tx+72<=w2n hu/\ (forall hp r ix,Yn s hp ->Ypj s hp bo bo bs r ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC s hp ix -> (forall b len,YRX bs tx(os0++fs)b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,YRX bs tx(os0++fs)b len ->YU b len buf 64) /\Yau(YRX bs tx(os0++fs))r/\Yau(YRX bs tx(os0++fs))ix).
Proof.
intros(hu&os&fs&ws&Hu&_&_&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&_&Gr&Uniq&_)Pre Bf Tx Low BsBuf BufTx P.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os0&o2&B0&B2& ->).
inversion B2 as[|spec r72 sl ol B72 Bnil];subst.
inversion Bnil;subst.
assert(InAll:forall r,List.In r((os0++[r72])++fs) ->List.In r(((os0++[r72])++fs)++ws))by(intros r I;apply List.in_app_iff;now left).
assert(Rd:forall r,List.In r((os0++[r72])++fs) ->Ybj s hu r)by(intros r I;exact(proj1(proj1 Gr r(InAll r I)))).
assert(Ap:forall r,List.In r((os0++[r72])++fs) ->Yau owns r)by(intros r I;exact(proj2(proj1 Gr r(InAll r I)))).
assert(I72:List.In r72((os0++[r72])++fs))by(apply List.in_app_iff;left;apply List.in_app_iff;right;now left).
assert(Distinct:forall q,List.In q(os0++fs) ->Yq r72<>Yq q).
{ intros q I E.
rewrite !List.map_app,<-!List.app_assoc in Uniq;cbn[List.app List.map]in Uniq.
apply(List.NoDup_remove_2 _ _ _ Uniq).
apply List.in_app_iff in I;rewrite E;destruct I as[I|I];apply List.in_app_iff;[left;now apply List.in_map|right;apply List.in_app_iff;left;now apply List.in_map]. }
assert(Above:forall q b len,List.In q((os0++[r72])++fs) ->YV q b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hu/\88<=w2n b/\24<=len).
{ intros q b len I S;destruct(Rd q I)as(L&W&Wide&Live).
destruct(YcF s hu _ _ _ _ Live L Wide b len S)as(B1&B3&B4).
pose proof(Ap q I _ _ b len Pre S)as A;unfold YU in A;change(w2n(n2w 88:word 64))with 88 in A;lia. }
assert(O:record_offset YaJ=72)by(vm_compute;reflexivity).
assert(TxHu:w2n tx+72<=w2n hu)by lia.
exists hu,os0,r72,fs;refine(conj Hu(conj B0(conj B72(conj Tr(conj Rd(conj TxHu _)))))).
intros hp r ix H Ret Name Size Ready.
unfold Yn in H,Hu;rewrite Hu in H;injection H as<-.
assert(r=r72).
{ destruct Ret as(_& (_&Slot) &_&_&_&RdR&_).
destruct B72 as((_&G72) &_);rewrite O in G72.
apply(Ya8 s hu hu r r72 RdR(Rd r72 I72));rewrite Slot in G72;now injection G72. }
subst r.
destruct(P hu(os0++[r72])fs ix Hu Bl Tr Rd Name Ready)as(S1&S2&S3).
split;[|split;[|split]].
- intros b len[(-> & ->)|[(-> & ->)|(q&I&S)]];[lia|lia|].
destruct(Above q b len(Yh06 os0 fs r72 q I)S);lia.
- intros b len[(-> & ->)|[(-> & ->)|(q&I&S)]];unfold YU;[lia|lia|].
pose proof(Ap q(Yh06 os0 fs r72 q I)buf 64 b len Bf S)as A;unfold YU in A;lia.
- intros b len c k K Sc;pose proof(Above r72 c k I72 Sc)as(Cb&_).
destruct K as[(-> & ->)|[(-> & ->)|(q&I&S)]].
+unfold YU;lia.
+exact(Ap r72 I72 tx 72 c k Tx Sc).
+exact(proj2 Gr r72 q(InAll r72 I72)(InAll q(Yh06 os0 fs r72 q I))(Distinct q I)b len c k S Sc).
- intros b len c k K Sc;destruct K as[(-> & ->)|[(-> & ->)|(q&I&S)]].
+pose proof(S2(n2w 88)(w2n bs+80-88)c k(or_introl(conj eq_refl eq_refl))Sc)as A;unfold YU in A|-*;change(w2n(n2w 88:word 64))with 88 in A;lia.
+exact(S2 tx 72 c k(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
+exact(S2 b len c k(or_intror(or_intror(ex_intro _ q(conj(Yh06 os0 fs r72 q I)S))))Sc).
Qed.
End Qbov.
Module Qbow.
Import QboC QboO QboM QzB QboY QboW Qboa Qbob.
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
Import Qay QZ Qan QRE Qboc.
Open Scope N_scope.
Import alignment.
Import QeW Qju Qcv Qau Qbh QbC Qa0 QeV Qar Qfq Qae QaL QaC QaT Qa7 QU QY QT QJ QZ QaP QbW Qiq Qdr Qbk QbA Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qaa Qiq QbC Qab QJ QaL Qar Qae.
Open Scope N_scope.
Import Qbh Qbk QbA Qa0 Qa7 Qa8 QayV Qyj Qag Qlr QMw Qzv QG.
Local Abbreviation Yhz:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")Ydu Yhz=true/\keeps_key(strlit "ts")YA7 Yhz=true.
Proof. split;reflexivity. Qed.
Import QbS QaC QMw ProtectedGlobal Qaa QRE Qfi QAg QgI Qb6b.
Import panLang.
Import QasI Q6B QG Qan QcR Qai QbOA Qew QboE Qb6c Qlr QAg.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboF Qk3 QEo QAj Qlr QeV QasI Qas3 QasH QayY QayN QboG QwL QboH Qb7V Qbod Qboe Qb0 QbNB Qcx Qboj Qb7Z Qbot QDm Qbou QCB QQf Qbv QCr Qbos Qbov Qg2 Qay.
  Definition scan_extra {F}(en:state 64 F)bs tx arr(X:word 64->N->Prop)b len:Prop:=X b len \/ (b=YD bs/\len=Ydk(YD bs)arr) \/exists h os r72 fs,Yn en h/\ List.Forall2(YaU en bs)block_rows os/\YaU en bs YaJ r72/\ List.Forall2(YaU en tx)tx_rows fs/\ (forall r,List.In r((os++[r72])++fs) ->Ybj en h r) /\ YRX bs tx(os++fs)b len.
Import Qtr.
  Definition YvB {F}(en:state 64 F)sources b len:Prop:=Ydd sources b len \/exists h ix,Yn en h/\FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq ix)) /\ YaC en h ix/\YV ix b len.
Definition Yh08 {F}(en:state 64 F)hp bs tx arr buf msg dir packet X scope r item:Prop:= (forall b len,YV item b len ->w2n b+len<=w2n bs) \/ (Yau(YV item)r/\Yau(fun b len=>b=buf/\len=64)item/\ Yau(YgzC en bs tx msg)item/\ (forall b len,w2n bs<=w2n b ->scan_extra en bs tx arr scope b len ->forall p width,YV item p width ->YU b len p width) /\ Ygyz en hp bs buf dir packet X r item).
Definition YUA {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)(X scope:word 64->N->Prop):Prop:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in forall hp r ix,Yn en hp ->Ypj en hp bo bo bs r ->FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC en hp ix ->exists addr slot ws item,Ya en(strlit "addr")addr/\Ya en(strlit "key")slot/\ (forall u hp,reached index_body en Ycs u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFF u X/\YjX u bs tx msg owns X/\ Yxn u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a)) /\ (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\YBc u hp buf X/\YjX u bs tx msg owns X/\ Yxn u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a)) /\ (forall before mid q,reached index_body en Ycs before ->Ypj before mid bo bo bs q ->Yq q=Yq r ->YFF before(YF8 bs q)) /\ sourceBase<=w2n ws/\ YbY en hp ws item/\ (w2n ws+40<=w2n bs/\Yh08 en hp bs tx arr buf msg dir packet X scope r item) /\Yau(YV ix)item/\ Ya5 start ws/\ let peers:=YgzC en bs tx msg in Yau(Yu5 peers buf)ix.
Theorem Yh09 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(extra scope:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YdW en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X en dir packet) ->Ydf en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->YbG en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YA b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall hp st,Yn en hp ->FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq st)) ->YaC en hp st ->w2n bs<=w2n(Yq st)) ->YsU en bs -> (forall h st,Yn en h ->FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq st)) ->YaC en h st ->forall b len,YV st b len ->X b len) -> (forall addr,Ya en(strlit "addr")addr ->YnD en tx addr) -> (forall hp r ix,Yn en hp ->Ypj en hp bo bo bs r ->FLOOKUP(globals en)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC en hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix) -> (forall b len,extra b len ->scan_extra en bs tx arr scope b len) ->YUA start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Ydf t bs tx buf arr msg owns(Yg0 en t X) /\ YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms(Yg0 en t X)t dir packet) /\named_storage_index_covered t(Yg0 en t X) /\YsU t bs/\Y2y t bs) /\YbG t msg/\(YmW en t tx wanted/\YQW en t tx/\Ycd extra en t/\YlS t bs bo buf extra/\Ygzz en t buf/\Yh00 t bs/\Ycd(YgzC en bs tx msg)en t).
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Geometry ScopeX Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YWP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
pose proof(HeaderFloor hp ix H Name Live)as IxLow.
assert(ReadRowAddr:Yq r=Y8(memory en)bs 72)by(change(Yq r=theWord(Yj en bs 72));now rewrite(proj2 Bind)).
pose proof(YCG r ix(proj2 Separation hp ix r H Name Live Ready ReadRowAddr))as RowsApart.
assert(SepBuf:forall b n,YF8 bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybo en bs _ _ YaJ Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj en bs 72=Word(Yq q))in Field.
assert(q=r)by(apply(Ya8 en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof WC as(_&_&_&WsBefore&Base&Wide&Stride&Contents).
assert(Bounds:forall b n,YV item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(exact(YhH _ _ _ _ _ _ Contents Base Stride)).
pose proof(Bounds(Yq item)88(or_introl(conj eq_refl eq_refl)))as HB.
assert(CacheBounds:forall b n,YY9 ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b len[(-> & ->)|C];[unfold sourceBase in WsLow;lia|exact(Bounds b len C)]. }
pose proof(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(YgzE en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp r Ts BsLow Order BsBuf BufTx H Ret)as Geo.
assert(PB:forall b len,YgzC en bs tx msg b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len C;exact(proj1(Geo b len C))).
assert(PA:forall b len,YgzC en bs tx msg b len ->YU b len buf 64)by(intros b len C;exact(proj1(proj2(Geo b len C)))).
assert(PR:Yau(YgzC en bs tx msg)r)by(intros b len p width C Seg;exact(proj2(proj2(Geo b len C))p width Seg)).
pose proof(YgzX en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns hp r Ts Ret)as Above.
assert(CacheRead:Yau(YY9 ws item)r).
{ intros b len p size Cell Piece;specialize(Above p size Piece);destruct Cell as[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[R0 _]];[specialize(L b len C);lia|exact(R0 b len p size C Piece)]]. }
assert(CacheBuf:forall b n,YY9 ws item b n ->YU b n buf 64).
{ intros b len[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[_[B0 _]]];[specialize(L b len C);lia|pose proof(B0 buf 64 b len(conj eq_refl eq_refl)C);unfold YU in*;lia]]. }
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
destruct(Geometry hp r ix H Ret Name Size Live)as(EB&EA&ER&EI).
set(combined:=fun b len=>YgzC en bs tx msg b len \/extra b len).
assert(CB:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len[C|C];[exact(PB b len C)|exact(EB b len C)]).
assert(CA:forall b len,combined b len ->YU b len buf 64)by(intros b len[C|C];[exact(PA b len C)|exact(EA b len C)]).
assert(CR:Yau combined r)by(intros b len p w[C|C]Sg;[exact(PR b len p w C Sg)|exact(ER b len p w C Sg)]).
assert(CI:Yau(Yu5 combined buf)ix).
{ intros b len p w[[C|C]|Buf]Sg;[exact(PI b len p w(or_introl C)Sg)|exact(EI b len p w C Sg)|exact(PI b len p w(or_intror Buf)Sg)]. }
enough(Post:(Ydf t bs tx buf arr msg owns(Yg0 en t X) /\ YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms(Yg0 en t X)t dir packet) /\named_storage_index_covered t(Yg0 en t X) /\YsU t bs/\Y2y t bs) /\YbG t msg/\YmW en t tx wanted/\YQW en t tx/\Ycd combined en t/\YlS t bs bo buf combined/\Ygzz en t buf/\Yh00 t bs).
{ destruct Post as(Wfinal&SepFinal&ObsFinal&OuterFinal&KeepFinal&FactsFinal&MovedFinal&ApartFinal);exact(conj Wfinal(conj SepFinal(conj ObsFinal(conj OuterFinal(conj(fun b len a E C=>KeepFinal b len a(or_intror E)C) (conj(Ygzy t bs bo buf combined extra FactsFinal(fun _ _ E=>or_intror E))(conj MovedFinal(conj ApartFinal(fun b len a E C=>KeepFinal b len a(or_introl E)C))))))))). }
assert(Select:Ygyy en hp bs buf dir packet X r ix item).
{ destruct CacheSeg as[L|(_&_&_&_&Choose)];[|exact(Choose ix Name Live)].
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Priv(conj Dir(conj Db(conj AT(conj CProt(conj Apart(conj _ PrivateBounds)))))))).
intros b len p w C Seg;pose proof(PrivateBounds b len C);specialize(L p w Seg);unfold YU;lia. }
clear Group Priv Dir Db AT CProt Apart PrivateBounds Bound Buffer origin registry R ks ns ord half parts records zones.
destruct Select as(origin&registry&R&ks&ns&ord&half&parts&records&zones&Group&Priv&Dir&Db&AT&CProt&Apart&CacheFrame&PrivateBounds).
refine(Yh02 input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r bo wanted D Sys At U Pair Low BsBuf BufTx Al KB A S Ts Sep Away Owned Key Suffix Alloc Group Priv Dir Db AT Ret RowLow Room ltac:(lia)H Pal Lim Front SepBuf CacheSites _ _ ltac:(lia)ltac:(lia)ltac:(lia)Al ltac:(lia)Name Size Live _ IxLow Apart RowsApart WsLow WC _ CacheBounds CacheRead CacheBuf _ Work combined(fun _ _ C=>or_introl C)CB CA CI CR _ Separation Ready(conj Live CProt)(Covers hp ix H Name Live)Run Cut).
- intros b len C;destruct(PrivateBounds b len C)as(L&K&E&Before0&_);auto.
- intros b len C;exact(proj2(proj2(proj2(proj2(PrivateBounds b len C))))).
- intros b len p width[C|(-> & ->)]SegI;pose proof(Covers hp ix H Name Live p width SegI)as Own.
+exact(Y6w X origin en hp dir registry R ks ns ord half parts records zones packet p width Group AT Dir Own(CProt p width SegI)b len C).
+exact(PI buf 64 p width(or_intror(conj eq_refl eq_refl))SegI).
- intros b len p width[[C|(-> & ->)]|I]Which.
+exact(CacheFrame b len p width C Which).
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
- intros before cache h Path Ptr0 Limit0 Time Ready0 Cache.
exact(YfuT input ctxt s0 k sys before cache h lower ws item D Sys(reached_trans _ _ _ _ _ _ At Path)U Pair InitialCache Ptr0 Limit0 Ready0 Time Cache).
- intros b len p width[[C|(-> & ->)]|I]Which.
+pose proof(CB b len C)as(_&_&_&BL0);destruct CacheSeg as[L|(_&_&Peers&More&_)];[specialize(L p width Which);unfold YU;lia|destruct C as[C|C];[exact(Peers b len p width C Which)|exact(More b len BL0(ScopeX b len C)p width Which)]].
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
Qed.
End Qbow.
Module Qbox.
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
Import lemmas.
Import Parameters.
Import alignment.
Import Qjn QbOJ Qbk QbW Qat QZ Qbow Qcv Qg2 QpU Qas3 Qay1 Qar Qau Qay QboD QboO QaT.
Open Scope N_scope.
  Theorem Yh0A {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix:YbQ en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yk9 pl bs msg item ->Ypj en hp bo bo bs r ->FLOOKUP(globals en)(Yaf false)=Some(ValWord(Yq ix)) ->w2n bs<=w2n(Yq ix) -> (forall p k,YV item p k ->w2n msg+176<=w2n p ->forall b len,YV ix b len ->YU b len p k) ->w2n bs<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=w2n(YD bs) ->w2n(YD bs)<=w2n arr+128 ->w2n arr+128<=w2n msg ->Yau(YvB en sources)item ->Yau(YV item)r/\Yau(fun b len=>b=buf/\len=64)item/\ Yau(YgzC en bs tx msg)item/\ Yau(scan_extra en bs tx arr(YvB en sources))item.
Proof.
intros(_&_&_&h&os&fs&warm& (_&_&_&Bt&Tf&Fm&_&_&_&_&Bl&Tr&Wa&Gr&_) &Cache)Loc(_& (_&Field) &_&_&_&R&_)Name IxLo IxHi BufLo BufHi KeyLo KeyHi ArrHi Live.
assert(Band:forall b len,w2n bs<=w2n b ->w2n b+len<=w2n msg+176 ->forall p k,YV item p k ->YU b len p k).
{ intros b len L U p k Seg;specialize(Loc p k Seg);unfold YU;lia. }
assert(Rows:forall q,List.In q((os++fs)++warm) ->Yau(YV q)item).
{ intros q I;apply YCG;intros b len p k S;apply(Cache q I b len p k(or_intror S)). }
split.
{ destruct(YEH _ _ _ 6%nat YaJ Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yj en bs 72=Word(Yq q))in Slot.
assert(I:List.In q((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact J).
assert(q=r)by(apply(Ya8 en h hp q r(proj1(proj1 Gr q I))R);congruence).
subst q;exact(YCG _ _(Rows r I)). }
split;[intros b len p k(-> & ->);apply Band;lia|split].
- intros b len p k[Peer|(h0&q&Ready&Slot&Seg)]Piece.
+destruct(Ygz2 en bs tx msg os fs warm ix b len Bl Tr Wa Name Peer)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I& -> & -> &_)]]]];try solve[apply Band;[lia|lia|exact Piece]].
*destruct(Loc p k Piece)as[(_&L)|High];[right;lia|exact(IxHi p k Piece High _ _(or_introl(conj eq_refl eq_refl)))].
*apply(Rows q I _ _ p k);[left;auto|exact Piece].
+destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &_)).
change(Yj en tx 32=Word(Yq src))in Tx.
assert(I:List.In src((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Ya8 en h0 h q src Ready(proj1(proj1 Gr src I)));congruence);subst q.
exact(Rows src I _ _ _ _ Seg Piece).
- intros b len p k[Scope|[(-> & ->)|(h0&old&r72&fresh&Ptr&B&B72&T&Rd&Keep)]]Piece.
+exact(Live _ _ _ _ Scope Piece).
+apply Band;[lia|unfold Ydk;lia|exact Piece].
+assert(E:old++[r72]=os).
{ refine(YhR en h0 h bs(block_rows++[YaJ]) (old++[r72])os _ Bl _ _).
- apply List.Forall2_app;[exact B|constructor;[exact B72|constructor]].
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
assert(G:fresh=fs).
{ apply(YhR en h0 h tx _ _ _ T Tr).
- intros q I;apply Rd;apply in_or_app;auto.
- intros q I;exact(proj1(proj1 Gr q ltac:(repeat rewrite in_app_iff;tauto))). }
destruct Keep as[(-> & ->)|[(-> & ->)|(q&I&Seg)]];try solve[apply Band;[lia|lia|exact Piece]].
refine(Rows q _ b len p k Seg Piece).
rewrite<-E,<-G;repeat rewrite in_app_iff in*;tauto.
Qed.
End Qbox.
Module Qboy.
Import Qar.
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
Import lemmas.
Import Parameters.
Import alignment.
Import QaC Qjn Qbox QboC QbOJ QbW Qat QbS Qbow Qa9 Qk3 Qas3 Qau Qay QwL Qae Qa7 Qcx.
Open Scope N_scope.
  Definition Yh0B {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YbY en bs ws item \/ ((exists kb,YbQ en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ Yk9 pl bs msg item/\Yau(YvB en sources)item/\ (forall h ix,Yn en h ->FLOOKUP(globals en)(Yaf false)=Some(ValWord(Yq ix)) ->YaC en h ix ->forall p k,YV item p k ->w2n msg+176<=w2n p ->forall b len,YV ix b len ->YU b len p k) /\ YdW en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygz0 en bs dir packet X item)).
Theorem Yh0C {F}(en:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item r:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Ydf en bs tx buf arr msg owns X ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->88<=w2n bs ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Yn en hp ->Ypj en hp bo bo bs r ->Yh0B en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->YbY en hp ws item/\Yh08 en hp bs tx arr buf msg dir packet X(YvB en sources)r item.
Proof.
intros owns Work(Lo&Hi)End Bs Floor Buf Tx H Ret[Early|((kb&Prefix) &Loc&Live&Index&Reg)].
- destruct Early as(Name&Slot&W&Space&L&Width&Wide&Contents).
split.
+pose proof(proj1(proj2(proj2(proj2 Ret))))as Limit.
refine(conj Name(conj Slot(conj W(conj Space(conj L(conj Width(conj Wide _))))))).
destruct Contents as(Min&Ak&An&Ao&E&Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia.
+left;intros b len I;pose proof(YhH en bs _ _ _ _ Contents L Wide b len I);lia.
- pose proof(proj1 Prefix)as(h&Ph&_&_&_&Cache).
assert(h=hp)by(unfold Yn in H,Ph;rewrite H in Ph;now injection Ph);subst h.
pose proof Reg as((h&_&_&_&_&_&_&_&Tf&Fm&_) &top&ps&rs&zs&os&fs&ix&Ptr&_&_&_&_&_&_&Name&_&Low&Ready&_).
destruct(Yh0A en hp bs pl rows n bo arr tx log buf msg fence first ws item kb sources r ix Prefix Loc Ret Name ltac:(lia)(Index top ix Ptr Name Ready)ltac:(lia)Tx ltac:(lia)ltac:(lia)ltac:(lia)Live)as(Read&Scratch&Peers&More).
split;[exact Cache|right].
exact(conj Read(conj Scratch(conj Peers(conj(fun b len(_:w2n bs<=w2n b)C p w=>More b len p w C) (Ygz1 en hp bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X r item Reg Work ltac:(lia)Floor Bs H Ret))))).
Qed.
End Qboy.
Module Qboz.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdr QaC Qbk QbW Qat Qeo QeJ QT Qeh QbS Qaa Qbh QbC Qcv QRE Qk3 QMw Qbi QaL Qar Qau QayG QfD Qae Qa7 Qa0 Qcy.
Open Scope N_scope.
Import panLang.
Definition Yh0D {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix b len:Prop:= (b=bs/\len=80) \/ (b=tx/\len=72) \/ (b=msg/\len=176) \/ (b=pl/\len=64) \/ (b=bo/\len=72) \/YeE s hp dir parts records zones b len \/YV ix b len \/exists os fs ws q,List.Forall2(YaU s bs)(block_rows++[YaJ])os/\ List.Forall2(YaU s tx)tx_rows fs/\List.Forall2(YaU s msg)message_access_rows ws/\ Ydc s hp owns((os++fs)++ws) /\List.In q((os++fs)++ws) /\YV q b len.
Lemma Yh0E {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:Yn s hp ->YjX s bs tx msg owns(Yh0D s hp bs tx msg pl bo owns dir parts records zones ix).
Proof.
intros Hp h os fs ws H B T W G a[C|[C|[C|(q&b&n&I&S&C)]]].
- exists bs,80;split;[left;auto|exact C].
- exists tx,72;split;[right;left;auto|exact C].
- exists msg,176;split;[right;right;left;auto|exact C].
- assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
exists b,n;split;[do 7 right;exists os,fs,ws,q;auto 8|exact C].
Qed.
Lemma Yh0F {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->forall a,Ygt pl bo a ->exists b n,Yh0D s hp bs tx msg pl bo owns dir parts records zones ix b n/\YA b n a.
Proof.
intros P B a[<-|[<-|[<-|[<-|[]]]]].
all:first[exists pl,64;split;[do 3 right;left;auto|unfold YA;rewrite Yo by lia;lia] |exists bo,72;split;[do 4 right;left;auto|unfold YA;rewrite Yo by lia;lia]].
Qed.
Lemma Yh0G {F}(s:state 64 F)hp bs tx msg pl bo(arr:word 64)buf(owns:word 64->N->Prop)dir parts records zones ix floor:88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->owns(n2w 88)(w2n bs+80-88) ->owns buf 64 ->YcV s hp dir parts records zones ->YwS dir records zones floor ->w2n bs<=floor ->YcI parts records zones buf 64 ->YaC s hp ix ->w2n arr+128<=w2n(Yq ix) ->Yau(fun b n=>b=buf/\n=64)ix ->forall b len,Yh0D s hp bs tx msg pl bo owns dir parts records zones ix b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n pl<=w2n b/\YU b len buf 64.
Proof.
intros L P B O A K T M Prefix Buffer Dir Floor BF(Cov&Rows&Lists)R Low Ap b len C.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(os&fs&ws&q&_&_&_&G&J&S)]]]]]]].
1-5:unfold YU;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YnP s hp dir parts records zones Dir b len D).
pose proof(Yvq s hp dir parts records zones floor Cat Floor b len D).
pose proof(YCL s hp dir parts records zones buf 64 Cat Cov Rows Lists b len D);unfold YU in*;lia.
- pose proof(YQK s hp ix R b len I).
destruct R as(Base&_&Wide&Live).
pose proof(YhH _ _ _ _ _ _ Live Base Wide b len I).
pose proof(Ap buf 64 b len(conj eq_refl eq_refl)I);unfold YU in*;lia.
- destruct(proj1 G q J)as((Base&_&Wide&Live) &Away).
pose proof(YcF s hp _ _ _ _ Live Base Wide b len S).
pose proof(Away _ _ _ _ Prefix S)as Before.
pose proof(Away _ _ _ _ Buffer S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Before;lia.
Qed.
  Definition Y6m {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64) (P:(word 64->N->Prop)->Prop):=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->P(Yh0D s hp bs tx msg pl bo owns dir parts records zones ix)).
Lemma Yh0H {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)P:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s hp ->Y6m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->exists X,P X/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n pl<=w2n b/\YU b len buf 64) /\ YjX s bs tx msg owns X/\ Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,Ygt pl bo a ->exists b n,X b n/\YA b n a).
Proof.
intros owns L A B O K T F0 Hp(Runtime&h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&PropX) &Last).
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
pose proof Runtime as(th&os&fs&ws&Ptr&_&_&_&TL&MF&Fst&Limit&_).
assert(th=hp)by(unfold Yn in Ptr,Hp;rewrite Hp in Ptr;now injection Ptr);subst th.
pose(X:=Yh0D s hp bs tx msg pl bo owns dir parts records zones ix).
exists X;split;[exact(PropX ix Name Ready)|split].
- assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(Buffer:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
exact(Yh0G s hp bs tx msg pl bo arr buf owns dir parts records zones ix floor L A B O K T ltac:(lia)ltac:(lia)Prefix Buffer Dir Floor F0(proj1(proj2(proj2(proj2 Regions))))Ready Start Scratch).
- split;[exact(Yh0E s hp bs tx msg pl bo owns dir parts records zones ix Hp)|split].
+split;[exact Runtime|exists hp,parts,records,zones,old,fresh,ix].
do 17(split;[assumption|]);split;[split;[exact Heat|intros b len C;do 5 right;left;exact C]|exact Last].
+split.
*intros q N R b len Seg.
rewrite Name in N;injection N as E.
assert(ix=q)by(exact(Ya8 s hp hp ix q(YaQ s hp ix Ready)(YaQ s hp q R)E)).
subst q;do 6 right;left;exact Seg.
*exact(Yh0F s hp bs tx msg pl bo owns dir parts records zones ix ltac:(pose proof(w2n_lt bs);lia)ltac:(pose proof(w2n_lt arr);lia)).
Qed.
End Qboz.
Module Qbp0.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC Qjn Qboz QbOJ QbW Qat Qeo QeJ Qeh QbS Qcv Qk3 QpU Qar Qau QayG Qae Qcy Qcx.
Open Scope N_scope.
Import panLang.
  Definition Yh0I {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)ws item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(exists kb,YbQ s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ Yk9 pl bs msg item/\ YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>forall p k,YV item p k ->w2n msg+176<=w2n p ->YcI ps rs zs p k/\ forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->forall b len,YV ix b len ->YU b len p k).
Theorem Yh0J {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yh0I s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->exists h,Yn s h/\YbY s h ws item/\ Y6m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item).
Proof.
intros PL BS BO A T Lo((kb& (h&Ptr&_&_&_&Ready) &_&_&top&os&fs&ws0& (_&_&_&Bt&Tf&Fm&_&_&_&_&B&Tr&W&Group&_) &Peers) &Loc&Runtime&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Far) &Last).
exists h;split;[exact Ptr|split;[exact Ready|]].
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(Loc p k Seg)as Place.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr&J&S)]]]]]]].
1-5:unfold YU;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
destruct Place as[Low|High].
+pose proof(Yvq s hp dir parts records zones floor Cat Floor b len D);right;lia.
+destruct(proj1(Far p k Seg High))as(Cov&Rec&Lists).
pose proof(YCL s hp dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- destruct Place as[Low|High];[|exact(proj2(Far p k Seg High)ix N R b len I)].
rewrite Name in N;injection N as E.
assert(index=ix)by(exact(Ya8 s hp hp index ix(YaQ s hp index Live)(YaQ s hp ix R)E)).
subst ix;pose proof(YQK s hp index R b len I);right;lia.
- assert(oo=os)by(apply(YhR s hp top bs _ _ _ B0 B);intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(YhR s hp top tx _ _ _ T0 Tr);intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws0)by(apply(YhR s hp top msg _ _ _ W0 W);intros r InR;[exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Group r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(Peers q J p k b len(or_intror Seg)S);unfold YU in*;lia.
Qed.
Import Qfi Qa7 Qbi.
Theorem Yh0K {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->88<=w2n pl ->w2n pl+64<=w2n ws ->YbY s bs ws item ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) ->exists h,Yn s h/\YbY s h ws item/\ Y6m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item).
Proof.
intros PL BS BO A T Lo L Early(Name&Slot&W&Space&Low&Width&Wide&Contents) (Runtime&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Named&Size&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions&Heat&Last).
pose proof Runtime as(top&_&_&_&Ptr&_&_&Bt&Tf&Fm&M&End&_).
assert(top=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
exists hp;split;[exact H|split].
{ refine(conj Name(conj Slot(conj W(conj Space(conj Low(conj Width(conj Wide _))))))).
destruct Contents as(Min&Ak&An&Ao&E&Rest);refine(conj Min(conj Ak(conj An(conj Ao(conj _ Rest)))));lia. }
split;[exact Runtime|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R b len p k C Seg.
pose proof(YhH s bs _ _ _ _ Contents Low Wide p k Seg).
pose proof(YQK s bs item(conj Low(conj Width(conj Wide Contents)))p k Seg).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr&J&S)]]]]]]].
1-5:unfold YU;lia.
- pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Yvq s hp dir parts records zones floor Cat Floor b len D);right;lia.
- rewrite Named in N;injection N as E.
assert(index=ix)by(exact(Ya8 s hp hp index ix(YaQ s hp index Live)(YaQ s hp ix R)E)).
subst ix;pose proof(YQK s hp index R b len I);right;lia.
- pose proof(proj2(proj1 Gr q J)(n2w 88)(w2n bs+80-88)b len ltac:(left;left;left;do 5 right;auto)S)as Away.
destruct(proj1(proj1 Gr q J))as(Base&_&WideQ&LiveQ).
pose proof(YcF s hp _ _ _ _ LiveQ Base WideQ b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qbp0.
Module Qbp1.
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
Import lemmas.
Import Parameters.
Import alignment.
Import QaC Qjn QboC QbOJ QbW Qat QbS Qbow Qk3 Qau Qae Qa7 Qcx.
Open Scope N_scope.
Import Qboy Qbp0 Qar.
  Definition Yh0L {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(w2n pl+64<=w2n ws/\YbY en bs ws item) \/ ((exists kb,YbQ en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ Yk9 pl bs msg item/\Yau(YvB en sources)item/\ (forall h ix,Yn en h ->FLOOKUP(globals en)(Yaf false)=Some(ValWord(Yq ix)) ->YaC en h ix ->forall p k,YV item p k ->w2n msg+176<=w2n p ->forall b len,YV ix b len ->YU b len p k) /\ YdW en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygz0 en bs dir packet X item)).
Theorem Yh0M {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:Yh0L en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->Yh0B en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item/\ ((w2n pl+64<=w2n ws/\YbY en bs ws item) \/Yh0I en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item).
Proof.
intros[Early|(Prefix&Loc&Live&Index&Reg)].
- split;[left;exact(proj2 Early)|now left].
- split;[right;exact(conj Prefix(conj Loc(conj Live(conj Index Reg))))|right].
destruct Reg as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&_&Far) &Last).
split;[exact Prefix|split;[exact Loc|split;[exact Runtime|]]].
exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros p k J L;split;[|intros q N R;exact(Index hp q H N R p k J L)].
destruct(Far p k J)as[Low|(_&Clear)];[|exact Clear].
destruct Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_);lia.
Qed.
End Qbp1.
Module Qbp2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QyE Qbp1 QboC QbOJ QbW Qat QCr QbS Qbow Qa9 Qk3 Qas3 QaQ Qar Qau Qay QzN QayG Qtr Qae Qcx.
Open Scope N_scope.
Import alignment.
Import Parameters.
Definition Yh0N {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(w2n pl+64<=w2n ws/\YbY en bs ws item) \/ ((exists h,Yn en h/\YbY en h ws item) /\Yk9 pl bs msg item/\ YZ en bs tx msg fence first(YdI msg item) /\ (forall p k,YdI msg item p k -> (forall b len,YvB en sources b len ->YU b len p k) /\ forall h ix,Yn en h ->FLOOKUP(globals en)(Yaf false)=Some(ValWord(Yq ix)) ->YaC en h ix ->forall b len,YV ix b len ->YU b len p k) /\ YdW en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygz0 en bs dir packet X item)).
Theorem Yh0O {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r:sourceBase<=w2n ws ->w2n ws+40<=w2n bs ->Yal bs tx ->w2n bs<=w2n arr+128 ->YjC s bs tx buf arr ->YlS s bs bo buf(Ydd sources) ->Yn s hp ->Ypj s hp bo bo bs r ->Yh0N s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->Yh0L s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Low End Key Bound Prot Peers Ptr Ret[Cold|((top&P&Ready) &Loc&High&Gap&Reg)];[now left|right].
split;[exists(YD bs);exact(YgwJ s bs pl rows n bo arr tx log buf msg fence first packet stop ws item top Low End Key P Ready Loc(proj1 Reg)High)|].
split;[exact Loc|split;[|split;[|exact Reg]]].
- destruct Reg as(_&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bd&Regions& (_& (_&st&Named&Size&Live&_) &_) &Last).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
intros b len p k C J;destruct(Loc p k J)as[(_&E)|A];[right|exact(proj1(Gap p k(conj J A))b len C)].
destruct C as[Src|(h1&q&H1&Nq&Rq&S)].
+pose proof(proj1(Peers hp r st Ptr Ret Named Size Live)b len Src);lia.
+assert(h1=hp)by(unfold Yn in Ptr,H1;rewrite Ptr in H1;now injection H1);subst h1.
destruct(Prot hp os fs q Ptr Bl Tr(fun v I=>proj1(proj1 G v I))Nq Rq)as(L&_).
pose proof(YQK s hp q Rq b len S);lia.
- intros h ix H N R p k J A;exact(proj2(Gap p k(conj J A))h ix H N R).
Qed.
End Qbp2.
Module Qbp3.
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
Import QbND QT Qch Qav QbEn QCy Qcd Qhq QTB Qk5 Q6B Qaq QJ QN SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Abbreviation getter:=(Yh guestFn_get_pre_tx_storage).
Definition Yh0P:=Eval vm_compute in grow_preparation 20(source_callees getter).
Definition getter_member:=Ydx Yh0P.
Definition Yh0Q:=Eval vm_compute in grow_preparation 20(List.filter(fun f=>negb(bool_decide(f=strlit "get_pre_tx_storage")))(callees(Yh guestFn_idx_start_storage))).
Definition Yh0R:=Ydx Yh0Q.
Example scan_scope_checks:forallb(YaG world_mark getter_member)(functions guestAst)=true/\ forallb(YaG(fun _=>false)getter_member)(functions guestAst)=true/\ excludes_site(fun _=>false)getter_member getter=true/\ forallb(YaG world_mark Yh0R)(functions guestAst)=true/\ forallb(fun f=>bool_decide(f=strlit "get_pre_tx_storage")||Yh0R f)(callees(Yh guestFn_idx_start_storage))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yh0S {F}(h y:state 64 F):code h=Yi ->reached(Yh guestFn_idx_start_storage)h Ycs y ->exists site x args ls rt,lreach(Yh guestFn_idx_start_storage)h site x/\ YN site(strlit "get_pre_tx_storage")args/\ QJ.entry_call x(strlit "get_pre_tx_storage")args getter ls rt/\ lreach getter(set_locals ls(dec_clock x))Ycs y.
Proof.
intros C At.
destruct scan_scope_checks as(M&G&B&Outside&All).
destruct(YfUn _ _ _ _ At)as[L|(site&x&f&args&b&ls&rt&L&Here&En&Rest)].
{ exfalso;refine(YkS _ _ _ _(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")]_ L(conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(Yda _ _ _ _ C L)as Cx.
pose proof(YKs _ _ _ _(Qch.lreach_sub _ _ _ _ L)Here)as In.
pose proof(proj1(forallb_forall _ _)All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(YOy _ _ _(set_locals ls(dec_clock x))_ _ M G B Cx Rest eq_refl).
- pose proof(YeL _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(YaS _ _ Outside _(set_locals ls(dec_clock x))_ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.
End Qbp3.
Module Qbp4.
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
Import Qbp3 Qex QT QU Qch QCy Qhq QKI Qkz Q6B Qaq QJ Qab Qbl QjZ QN SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Abbreviation getter:=(Yh guestFn_get_pre_tx_storage).
Import extra.
Theorem Yh0T {F}(s y:state 64 F)addr:code s=Yi ->Ya s(strlit "addr")addr ->lreach getter s Ycs y ->exists en fin rv,Yl en=Yl s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yl y=Yl fin.
Proof.
intros C Key L.
assert(Here:YN Ycs(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[Yh guestFn_get_pre_tx_storage body]in L.
apply Yf9 in L;destruct L as[[E0 _]|(b&ls&rt&v&mid&En&Get&_&_&L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
pose proof(Ydz6(set_locals ls(dec_clock s))mid v C Get)as Frame.
set(after:=set_var(strlit "v")v(set_locals(locals s)mid))in L.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
apply Yew in L;destruct L as[[E0 _]|[L|(u&Test&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YkS;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval after _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval after _)as[x|]in Test;try discriminate Test;destruct(_<=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as<-.
apply Yew in L;destruct L as[[E0 _]|[L|(before&Mark&L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply YkS;[|exact L|exact Here];vm_compute;reflexivity. }
apply Yf9 in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&Last)].
2:{ exfalso;eapply YkS;[|exact Last|exact Here];vm_compute;reflexivity. }
destruct(Ydi after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>exists en,fin,rv end.
exact(conj Frame(conj eq_refl(conj Body Exit))).
Qed.
Example scan_getter_sites:forallb(fun p=>negb(YZB(strlit "get_pre_tx_storage")p)||bool_decide(p=Yrd true))(subs index_body)=true.
Proof. vm_compute;first[reflexivity|match goal with|-context[?d(?a= ?b)]=>destruct(d(a=b));[reflexivity|congruence]end]. Qed.
Theorem Yh0U {F}(s y:state 64 F)addr:code s=Yi ->Ya s(strlit "addr")addr ->reached index_body s Ycs y ->exists x en fin rv,lreach index_body s(Yrd true)x/\ Yl en=Yl x/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yl y=Yl fin.
Proof.
intros C Key At.
destruct(Yh0S s y C At)as(site&x&args&ls&rt&L&Call&En&Inside).
pose proof(Yda _ _ _ _ C L)as Cx.
pose proof(proj1(forallb_forall _ _)scan_getter_sites site(Qch.lreach_sub _ _ _ _ L))as Site.
apply orb_true_iff in Site as[Bad|Site].
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];discriminate Bad. }
apply bool_decide_spec in Site;subst site.
destruct Call as[_<-].
assert(A:Ya x(strlit "addr")addr).
{ unfold Ya;rewrite(Yjk(strlit "addr")index_body s(Yrd true)x ltac:(vm_compute;reflexivity)L);exact Key. }
destruct En as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cx,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
exists x;lazymatch type of Inside with lreach _ ?st _ _=>destruct(Yh0T st y addr Cx eq_refl Inside)as(en&fin&rv&Rest)end.
exists en,fin,rv;exact(conj L Rest).
Qed.
End Qbp4.
Module Qbp5.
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
Import QaC QcC Qbp4 Qat QT Qag QU QbS QboW QQ QKI Qac Q6B QJ Qab Q4N Qfi Qar SiteTracker QnX QbO8 Qcx.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
  Theorem Yh0V {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped s ->Ya s(strlit "addr")addr ->sourceBase<=w2n ws -> (forall x,lreach index_body s(Yrd true)x ->Tables x/\YnD x tx addr/\YbY x bs ws item) ->reached index_body s Ycs y ->YbY y bs ws item/\Tables y.
Proof.
intros owns Tables M Key Low Pre At.
destruct(Yh0U s y addr(proj1 M)Key At)as(x&en&fin&rv&L&Entry&Addr&Run&Exit).
destruct(Pre x L)as(Tx&Ix&Cache).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as Mx.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(YrX x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Tx)as Te.
destruct(YgzP x en tx addr Entry Ix)as(aw&Cell&Index).
destruct(YfxX en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te Addr Cell Index Run)as(Done&Keep).
split;[|exact(YrX fin y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)].
change(YbY(Yl y)bs ws item);rewrite Exit;change(YbY fin bs ws item).
assert(C:YbY en bs ws item)by(change(YbY(Yl en)bs ws item);rewrite Entry;exact Cache).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiR en fin bs bs ws item C(N.le_refl _)_ D B _).
- exact(Yap _ _(proj1 decoder_keeps_ws)(Yh guestFn_record_pre_state_read,en)(proj1 Me)eq_refl _ _ Run).
- intros b len a Seg W.
destruct(YlB en bs ws item Low C b len Seg)as(H&_&End).
apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;do 5 right;auto.
+unfold YA in*;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qbp5.
Module Qbp6.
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
Import Q8E Qew QT QU QCy Qhq QwM QQ QKI Qkz Qaq Qab QjZ QN SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Theorem Yh0W {F}(s x:state 64 F)buf(P:state 64 F->Prop):mapped s ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall a b,Yl b=Yl a ->P a ->P b) -> (forall p a b,YBw p ->mapped a ->Ya a(strlit "kb")buf ->evaluate(p,a)=(None,b) ->P a ->locals b=locals a/\P b) ->P s ->lreach index_body s(Yrd true)x ->P x.
Proof.
intros M KB Frame Step Init L.
assert(Here:YN(Yrd true)(strlit "get_pre_tx_storage")[Var Local(strlit "addr");Var Local(strlit "key")])by exact(conj eq_refl eq_refl).
cbn[Yh guestFn_idx_start_storage body]in L.
apply YmB in L;destruct L as[[E _]|(v&Read&_&L)];[discriminate E|].
change(FLOOKUP(globals s)Ybt=Some v)in Read;rewrite KB in Read;injection Read as<-.
set(cur:=set_var(strlit "kb")(ValWord buf)s)in L.
assert(K:Ya cur(strlit "kb")buf)by(unfold cur,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:P cur)by exact(Frame s cur eq_refl Init).
assert(Mc:mapped cur)by exact M.
do 3(apply Yew in L;destruct L as[[E _]|[L|(next&Run&L)]]; [discriminate E|exfalso;eapply YkS;[|exact L|exact Here];vm_compute;reflexivity|];lazymatch type of Run with evaluate(?p,_)=_=>destruct(Step p cur next ltac:(unfold YBw;auto 6)Mc K Run R)as(Loc&R')end;assert(K':Ya next(strlit "kb")buf)by(unfold Ya;rewrite Loc;exact K);pose proof(YI _ _ _ _ Run Mc)as M';clear Mc K R Loc Run;clear cur;rename next into cur,R' into R,K' into K,M' into Mc).
apply Yf9 in L;destruct L as[[E _]|(b&ls&rt&val&mid&En&Get&_&_&L)].
{ rewrite E in Here;destruct Here as[Bad _];discriminate Bad. }
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mc)En D)as ->.
pose proof(YwX(set_locals ls(dec_clock cur))mid val(proj1 Mc)Get)as Eq.
apply Yew in L;destruct L as[[E _]|[L|(before&Test&L)]].
{ discriminate E. }
{ exfalso;eapply YkS;[|exact L|exact Here];vm_compute;reflexivity. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval _ _)as[[[w]| |]|]eqn:W;try discriminate Test.
destruct(negb _)eqn:Zero in Test.
{ rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(eval _ _)as[z|]in Test;try discriminate Test;destruct(_<=? 32)in Test;discriminate Test. }
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;injection Test as<-.
apply Yf9 in L;destruct L as[[_ ->]|(br&lr&rr&vr&zr&_&_&_&_&Last)].
- apply(Frame cur);[exact Eq|exact R].
- exfalso;eapply YkS;[|exact Last|exact Here];vm_compute;reflexivity.
Qed.
End Qbp6.
Module Qbp7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qbk Qb4C QYd QbW Qat QlK QeJ Q5K Qde QZ QT QU QbS Qaa QcJ QQ Qb4A QAt QbC Qcv Qb4D Qk3 QpU QaL Qar Qau Qg0 QaT Qae Qa7 QbA Qa0 Qcy Qb4B.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yh0X {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop)(pieces:word 64->N->Prop)(avoid:table_instance->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YdW s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>(forall p k,pieces p k ->YcI parts records zones p k) /\ forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->avoid ix) ->List.In br(block_rows++[YaJ]) ->Yj s bs(record_offset br)=Word dst ->YemG s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YdW t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>(forall p k,pieces p k ->YcI parts records zones p k) /\ forall ix,FLOOKUP(globals t)(Yaf false)=Some(ValWord(Yq ix)) ->YaC t hp ix ->avoid ix) /\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yeos s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BaseCover M(Yd6 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Bin D Operand Dst Key Value Run)as(Tz&Protected).
pose proof(proj1 Tz)as FinalRuntime.
pose proof(Yeoq s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh))(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers/\Ybj s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(YemH s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit&Query).
destruct(Yeoj s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YV8 t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &SlabE);split;[split;[now apply MovePacket|]|].
2:{ destruct SlabE as(Shield&Clear);split.
- intros c k S;destruct(Shield c k S)as((p&size&Cover&L&R) &Sep).
split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep].
- intros q N R;rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto)),IndexName in N.
injection N as E.
assert(index=q)by(exact(Ya8 t top top index q(YaQ t top index Ix)(YaQ t top q R)E)).
subst q;exact(Clear index IndexName IndexReady). }
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
Qed.
End Qbp7.
Module Qbp8.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdr Qbk QbW Qks QeJ Qwj Qde QZ Qeh Qaa QQ Qcv Qk3 QpU Qoq QVq Qbi QaQ Qar Qau Qae Qa7 QbA Qa0 Qcy.
Open Scope N_scope.
  Theorem Yh0Y {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(pieces:word 64->N->Prop)(avoid:table_instance->Prop):mapped s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>(forall p k,pieces p k ->YcI parts records zones p k) /\ forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->avoid ix) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->owns buf 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>(forall p k,pieces p k ->YcI parts records zones p k) /\ forall ix,FLOOKUP(globals t)(Yaf false)=Some(ValWord(Yq ix)) ->YaC t hp ix ->avoid ix).
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &Shield&Clear) &IX)Before After Own G Dom Byte Write.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(WordFrame:forall b n a,YU b n buf 64 ->YA b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YAc s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)buf 64 b k Own Seg);unfold YU;[right|left];lia. }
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
assert(Protected:YcI parts records zones buf 64)by exact Buf.
assert(Dt:YcV t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(Yp0 s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YCL s hp dir parts records zones buf 64 C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaC s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YaC t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaC t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia. }
assert(HeatT:YBO t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeYe s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yl6 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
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
- split;[exact(conj Packet HeatT)|split;[exact Shield|]].
intros q N R;rewrite G,Name in N;injection N as E.
assert(index=q)by(exact(Ya8 t hp hp index q(YaQ t hp index Ix)(YaQ t hp q R)E)).
subst q;exact(Clear index Name Ready).
Qed.
End Qbp8.
Module Qbp9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qmq QcC Qbp0 Qbk Qbp7 QYd QbW Qat QeJ QT Q70 QbS QI0 QQ Qk3 QjQ Qar Qau QaT Qae.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qbp8 QbC Qaa.
Theorem Yh0Z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:mapped s ->Yh0I s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n ws+40<=w2n bs ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Yh0I t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M((kb&Prefix) &Loc&Runtime&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Far) &Last)Early Late Ws Gl Dom Byte Words.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(cache:=Ynh ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>YV item p k/\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,YV ix b len ->YU b len p k).
pose proof(YFS s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun h ps rs zs=>(forall p k,pieces p k ->YcI ps rs zs p k) /\ forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->avoid ix)).
{ split;[exact(Yrg s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k(J&L);exact(proj1(Far p k J L)).
- intros ix N R p k(J&L);exact(proj2(Far p k J L)ix N R). }
assert(Buf:both buf 64).
{ left;left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yh0Y s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid M Both Early Late Buf Gl Dom Byte Words)as(Rt&Rest).
split.
- exists kb;destruct Prefix as((h&Ptr&A&Lim&Low&C) &Clear&Gap&_).
refine(YP5 t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap(YdZ t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
exists h;refine(conj _(conj A(conj Lim(conj Low _)))).
+unfold Yn;now rewrite Gl.
+refine(YiR s t h h ws item C(N.le_refl _)ltac:(now rewrite Gl)Dom Byte _).
pose proof Runtime as(_&_&_&_&_&_&_&_&TF&FM&_).
intros b len a[(-> & ->)|Seg] [StartA EndA];apply Words;[left;lia|].
specialize(Loc b len Seg);lia.
- split;[exact Loc|split;[exact(YdZ t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h&ps&rs&zs&os&fs&ix&P&Cd0&B&T&Gr&St&Sp&N&W&Lo&R&Ap&Sc&Sa&Fl&Bd&Reg& (Heat0&Shield&Clear) &End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End Qbp9.
Module QbpA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qmq QcC Qbp0 Qbk Qbp7 QYd QbW Qat QeJ QZ QT Qag Q70 QU QbS QI0 QQ Qk3 QjQ Qar Qau QqV QnX QaT Qae.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yh0a {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item tab aw key ret:mapped s ->Yh0I s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->Yj s bs 72=Word tab ->Yj s tx 32=Word aw ->Yiz s aw key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yh0I t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M((kb&Prefix) &Loc&Runtime&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Far) &Last)D S I Tk K V Run.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(cache:=Ynh ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>YV item p k/\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,YV ix b len ->YU b len p k).
pose proof(YFS s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun h ps rs zs=>(forall p k,pieces p k ->YcI ps rs zs p k) /\ forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->avoid ix)).
{ split;[exact(Yrg s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k(J&L);exact(proj1(Far p k J L)).
- intros ix N R p k(J&L);exact(proj2(Far p k J L)ix N R). }
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
assert(Q:YemG s tx YaJ both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(Yh0X s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaJ tab key(n2w 1)ret both pieces avoid(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt&Rest) &Keep).
split.
- exists kb;destruct Prefix as((h&Ptr&A&Lim&Low&C) &Clear&Gap&_).
refine(YP5 t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap(YdZ t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
destruct(YpM s t h ret M Ptr A Lim Run)as(_&top&Pt&_&Grow&Cap).
pose proof Rt as(h0&_&_&_&P&Al&_).
assert(h0=top)by(unfold Yn in P,Pt;rewrite Pt in P;now injection P);subst h0.
exists top;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YiR s t h top ws item C Grow _ Dom Byte _).
+exact(Yap _ _(proj1 decoder_keeps_ws)(setter,s)(proj1 M)eq_refl _ _ Run).
+intros b len a Reg WordAt;exact(Keep b len a(or_intror(or_intror Reg))WordAt).
- split;[exact Loc|split;[exact(YdZ t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h&ps&rs&zs&os&fs&ix&P&Cd0&B&T&Gr&St&Sp&N&W&Lo&R&Ap&Sc&Sa&Fl&Bd&Reg& (Heat0&Shield&Clear) &End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End QbpA.
Module QbpB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qboz QbOJ QbW Qat Qeo QeJ Qeh QbS Qcv Qk3 QjQ QpU Qbi Qar Qau Qlr QayG Qae Qcy.
Open Scope N_scope.
Import alignment.
Definition Yh0b(msg:word 64)st item p k:=YV st p k \/ (YV item p k/\w2n msg+176<=w2n p).
Definition Yh0c {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)st item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yh0b msg st item in let both:=fun b len=>owns b len \/Y b len in FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq st)) /\Yav st=60/\ (forall h,Yn s h ->YaC s h st) /\ Yk9 pl bs msg item/\Yau(YV st)item/\ (forall p k,Y p k ->w2n arr+128<=w2n p/\YU tx 72 p k/\YU msg 176 p k/\YU buf 64 p k) /\ YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun h ps rs zs=>(forall p k,Y p k ->YcI ps rs zs p k) /\ forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->Yau Y ix).
Theorem Yh0d {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Y6m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun X=>YBc s h buf X/\Yau X item/\Yau(YV st)item).
Proof.
intros L PL B O A K F0 H(Named&Size&Live&Loc&Gap&Order&Runtime&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Shield&Clear) &Last).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=Yh0b msg st item).
pose proof(YdZ s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top&os&fs&ws&P&_&_&Bt&Tf&Fm&_&_&_&_&Block&Tx&Warm&Gr&_).
assert(top=h)by(unfold Yn in P,H;rewrite H in P;now injection P);subst top.
set(X:=Yh0D s h bs tx msg pl bo owns dir parts records zones ix).
assert(Disjoint:forall b len p k,X b len ->Y p k ->YU b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low&Tx0&Msg&Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU in*;lia.
- destruct(Shield p k J)as(Cov&Rec&Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YCL s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- pose proof(Clear ix N R p k b len J I);unfold YU in*;lia.
- assert(oo=os)by(apply(YhR s h h bs _ _ _ B0 Block);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(YhR s h h tx _ _ _ T0 Tx);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(YhR s h h msg _ _ _ W0 Warm);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YU in*;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP&EndP)|High].
+assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Ya8 s h h index ix(YaQ s h index Ready)(YaQ s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU;lia.
*pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Yvq s h dir parts records zones floor Cat Floor b len D);right;lia.
*pose proof(YQK s h index R b len I);right;lia.
*pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq&_&Wq&Rq).
pose proof(YcF s h _ _ _ _ Rq Bq Wq b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.
End QbpB.
Module QbpC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QbpB Qbp8 Qbk Qbp7 QYd Qat QZ QT Qag QU QbS Qaa QI0 QQ QbC Qar Qau QqV QayE QaT Qae Qa7.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem Yh0e {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:mapped s ->Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->Yh0c t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros M(Named&Size&Live&Loc&Gap&Order&Both)Early Late Gl Dom Byte Words.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(pieces:=Yh0b msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yau pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
destruct(Yh0Y s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid M Both Early Late Buf Gl Dom Byte Words)as(Rt&Rest).
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold Yn in H;rewrite Gl in H.
destruct(Live h H)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
refine(Yf3 s t h h _ _ _(table_lanes st)_ R(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J[L U];apply Words;destruct(Order b len(or_introl J))as(_&_&_&Of);unfold YU in Of;lia.
Qed.
  Definition scan_words {F}(s t:state 64 F)(bs msg:word 64)item:=memaddrs t=memaddrs s/\be t=be s/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\ (forall b len a,YV item b len ->w2n msg+176<=w2n b ->YA b len a ->memory t a=memory s a) /\ forall h top,Yn s h ->Yn t top ->w2n h<=w2n top.
Lemma scan_words_trans {F}(s t u:state 64 F)bs msg item: (exists h,Yn t h) ->scan_words s t bs msg item ->scan_words t u bs msg item ->scan_words s u bs msg item.
Proof.
intros(h&Ptr)(D&B&L&A&G)(D' &B' &L' &A' &G').
split;[now rewrite D'|split;[now rewrite B'|split;[|split]]].
- intros a I J;rewrite(L' a I J);exact(L a I J).
- intros b len a I J C;rewrite(A' b len a I J C);exact(A b len a I J C).
- intros x y P Q;exact(N.le_trans _ _ _(G x h P Ptr)(G' h y Ptr Q)).
Qed.
Lemma Yh0f {F}(s t:state 64 F)(bs msg buf:word 64)item:w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->scan_words s t bs msg item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _(conj _ _)))).
- intros;apply Keep;lia.
- intros b len a _ L C;apply Keep;unfold YA in C;lia.
- intros h top P Q;unfold Yn in*;rewrite G,P in Q;now injection Q as<-.
Qed.
Theorem Yh0g {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret:mapped s ->Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yj s bs 72=Word tab ->Yj s tx 32=Word aw ->Yiz s aw key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yh0c t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item/\ scan_words s t bs msg item.
Proof.
intros M(Named&Size&Live&Loc&Gap&Order&Both)D S I Tk K V Run.
set(base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(pieces:=Yh0b msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=Yau pieces).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
assert(Q:YemG s tx YaJ both key).
{ right;exists(Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(Yh0X s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaJ tab key(n2w 1)ret both pieces avoid(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt&Rest) &Keep).
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(conj Dom(conj Byte(conj _(conj _ _)))).
- intros a L U;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;left;do 5 right;auto.
+unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a J H;exact(Keep b len a(or_intror(or_intror(conj J H)))).
- intros h top P Qtop;pose proof(proj1 Both)as(h0&_&_&_&Ptr&A&Lim&_).
assert(h0=h)by(unfold Yn in P,Ptr;rewrite P in Ptr;now injection Ptr);subst h0.
destruct(YpM s t h ret M P A Lim Run)as(_&u&Pu&_&Grow&_).
unfold Yn in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as<-. }
refine(conj _(conj Size(conj _(conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(Yap _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h&_&_&_&Ptr&A&Lim&_).
destruct(YpM s t h ret M Ptr A Lim Run)as(_&h0&P&_&Grow&Cap).
assert(h0=top)by(unfold Yn in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base&W&Wide&R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yf3 s t h top _ _ _(table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(or_introl J))WordAt).
Qed.
End QbpC.
Module QbpD.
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
Import Qbp4 Qzv QT Qch Qav QCy Qcd QcB Qhq QTB QKI Qk5 QJ Qab QN SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Local Abbreviation getter:=(Yh guestFn_get_pre_tx_storage).
Definition Yh0h(p:prog 64):=match p with|DecCall k _ f[panLang.Const w]_=>bool_decide(k=strlit "rec" /\f=strlit "alloc" /\w=n2w 32) |_=>false end.
Definition Yh0i:=Eval vm_compute in grow_preparation 20(source_callees index_body).
Definition Yh0j:=Ydx Yh0i.
Example scan_allocation_checks:forallb(YaG Yh0h Yh0j)(functions guestAst)=true/\ forallb(YaG(fun _=>false)Yh0j)(functions guestAst)=true/\ excludes_site(fun _=>false)Yh0j index_body=true/\ forallb(fun p=>negb(Yjr Yh0h p)||YZB(strlit "get_pre_tx_storage")p)(subs index_body)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma lexical_parent {F} root(s:state 64 F)q y mark:lreach root s q y ->mark q=true ->mark root=false ->exists site x,lreach root s site x/\lchild site x q y/\Yjr mark site=true.
Proof.
intros L A B;inversion L as[|p x q0 y0 At Edge];subst;[congruence|].
exists p,x;split;[exact At|split;[exact Edge|]].
destruct Edge;cbn[Yjr];try exact A;try solve[rewrite A;reflexivity|rewrite A;apply orb_true_r].
destruct(negb _)in A;rewrite A;[reflexivity|apply orb_true_r].
Qed.
Import Qaf QU Qex Q6B.
Import extra.
Local Opaque guestAst Yi evaluate.
Theorem Yh0k {F}(s y:state 64 F)addr:code s=Yi ->Ya s(strlit "addr")addr ->reached index_body s(YhT true)y ->exists x g z v,lreach index_body s(Yrd true)x/\ reached index_body s getter g/\Yl g=Yl x/\ evaluate(getter,g)=(Some(panSem.Return v),z) /\Yl y=Yl z/\Ya g(strlit "addr")addr.
Proof.
intros C Key At.
destruct scan_allocation_checks as(Closed&All&Root&Sites).
pose proof(YOy _ _ _ _ _ _ Closed All Root C At eq_refl)as L.
destruct(lexical_parent _ _ _ _ Yh0h L eq_refl eq_refl)as(p&x&Px&Step&Parent).
pose proof(Qch.lreach_sub _ _ _ _ Px)as I.
pose proof(proj1(forallb_forall _ _)Sites p I)as Check.
cbv beta in Check;rewrite Parent in Check.
pose proof(proj1(forallb_forall _ _)scan_getter_sites p I)as Site.
change(YZB(strlit "get_pre_tx_storage")p=true)in Check.
cbv beta in Site;rewrite Check in Site;cbn[negb orb]in Site;apply bool_decide_spec in Site;subst p.
unfold Yrd in Step;cbn[Ye4o]in Step.
inversion Step as[| | | | | | |k sh f args q s0 bd ls rt val u En Run];subst.
assert(D:FLOOKUP Yi(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(Yda _ _ _ _ C Px)En D)as ->.
exists x,(set_locals ls(dec_clock x)),u,val;split;[exact Px|split].
{ eapply reached_child;[exact(Yaa _ _ _ _ Px)|eapply bound_run;exact En]. }
refine(conj eq_refl(conj Run(conj eq_refl _))).
pose proof(Yda _ _ _ _ C Px)as Cx.
assert(A:Ya x(strlit "addr")addr).
{ unfold Ya;rewrite(Yjk(strlit "addr")index_body s(Yrd true)x ltac:(vm_compute;reflexivity)Px);exact Key. }
destruct En as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite Cx,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem Yh0l {F}(s y:state 64 F)addr:code s=Yi ->Ya s(strlit "addr")addr ->reached index_body s(YhT true)y ->exists x,lreach index_body s(Yrd true)x/\ (Yl y=Yl x \/exists en fin before last rv v,Yl en=Yl x/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yl before=Yl fin/\reached index_body s Ycs before/\ evaluate(Ycs,before)=(Some(panSem.Return v),last) /\Yl y=Yl last).
Proof.
intros C Key At.
destruct(Yh0k s y addr C Key At)as(x&g&z&v&L&Hit&E&Run&Exit&Arg).
exists x;split;[exact L|].
destruct(Ydz7 _ s g z addr v Hit(YJ _ _ C _ _ Hit)Arg Run)as[Frame|(en&fin&before&last&rv&_&Entry&K&Mark&Back&_&Site&Suf&End)].
- left;exact(eq_trans Exit(eq_trans Frame E)).
- right;exists en,fin,before,last,rv,v.
exact(conj(eq_trans Entry E)(conj K(conj Mark(conj Back(conj Site(conj Suf(eq_trans Exit End))))))).
Qed.
End QbpD.
Module QbpE.
Import Qae.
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
Import QaC Qbp4 Qat QT QU QbS QboW QQ Q6B QJ Qab SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
Import Qbp5 Qbp6 Q8E Qew QbC Qaa ProtectedGlobal.
Import Qqa QbA Qbk QZ Qau QbpC QbpB QbpD Qzv QjQ QaQ.
Theorem Yh0m {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reserve:=fun u=>Yh0c u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in let Cache:=fun u=>Reserve u/\scan_words s u bs msg item in mapped s ->Ya s(strlit "addr")addr ->FLOOKUP(globals s)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YnD s tx addr ->Reserve s ->reached index_body s(YhT true)y ->Cache y \/exists before last v,reached index_body s Ycs before/\Cache before/\ evaluate(Ycs,before)=(Some(panSem.Return v),last) /\Yl y=Yl last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,Yn u h).
{ intros u(_&_&_&_&_&_&_&h&_&_&_&_&_&_&H&_);eauto. }
assert(High:w2n buf+64<=w2n msg).
{ destruct R0 as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
assert(C:Cache s).
{ split;[exact R0|exact(Yh0f s s bs msg buf item ltac:(lia)High eq_refl eq_refl eq_refl(fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a -> (forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma(Ra&Wa)G D B W;split.
- exact(Yh0e a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Ma Ra Before After G D B W).
- exact(scan_words_trans s a b bs msg item(Ptr a Ra)Wa(Yh0f a b bs msg buf item ltac:(lia)High G D B W)). }
assert(Frame:forall a b,mapped a ->Yl b=Yl a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E) (fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Yh0l s y addr(proj1 M)Key At)as(x&L&Cases).
assert(Base:forall u,Cache u ->YZ u bs tx msg fence first owns).
{ intros u((_&_&_&_&_&_&R&_) &_).
exact(YdZ u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u/\YnD u tx addr/\Cache u).
assert(Px:P x).
{ refine(Yh0W s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma&Ia&Ca).
refine(conj _(conj(YgzP a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yl b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_&Ia&Ca).
destruct(YMe a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(YgzQ a b bs tx msg fence first owns buf addr(Base a Ca)Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YI _ _ _ _ Ev Ma)(conj Ib(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx&I&Cached).
destruct Cases as[E|(en&fin&before&last&rv&v&Entry&Addr&Run&Exit&At0&Ev&E)].
{ left;exact(Frame x y Mx E Cached). }
right;exists before,last,v;refine(conj At0(conj _(conj Ev E))).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin before(YI _ _ _ _ Run Me)Exit).
pose proof(Base en Ce)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo en bs _ _ YaJ Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YpK en fin bs(Yq q)rv(proj1 Me)Bs Slot Run)as(u&z&ret&key&Eu&Ez&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Eu;exact Me).
apply(Frame z fin(YI _ _ _ _ Body Mu)Ez).
destruct(YgzP x u tx addr(eq_trans Eu Entry)I)as(aw&Cell&Index).
assert(D:Yj u bs 72=Word(Yq q))by(change(Yj(Yl u)bs 72=Word(Yq q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru&Wu).
destruct(Yh0g u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Yq q)aw addr ret Mu Ru D Cell Index T K V Body)as(Rz&Wz).
exact(conj Rz(scan_words_trans s u z bs msg item(Ptr u Ru)Wu Wz)).
Qed.
End QbpE.
Module QbpF.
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
Import QaC QbW Qat QT QbS QQ Qcv QRE QMw Qb5d Qar Qau Qlr Qae Qa7 Qcy Qad.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import alignment.
Definition Yh0n {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)(wanted:word 64->Prop)(X:word 64->N->Prop):=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\YBc s hp buf X/\YjX s bs tx msg owns X/\ Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a).
Theorem Yh0o {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yh0n s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;Yaf true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YA b n a ->memory t a=memory s a) -> (forall st,FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq st)) ->YaC s hp st ->forall b n a,YV st b n ->YA b n a ->memory t a=memory s a) ->Yh0n t top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns M H P Al Span(Bounds&Gap& (st&Named&Size&Live&Sep) &Cover&Dc&Ic&Wc)G Dom Byte Keep StKeep.
assert(Move:forall r,YaC s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YaC t top r).
{ intros r(Base&W&Wide&R)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp top _ _ _(table_lanes r)_ R(proj1 Span)W eq_refl Dom Byte Kept). }
split;[intros b k B;pose proof(Bounds b k B);lia|split;[exact Gap|split]].
- exists st;split;[rewrite G by(cbn;tauto);exact Named|exact(conj Size(conj(Move st Live(StKeep st Named Live))Sep))].
- split;[|split].
+refine(YetO s t bs tx msg fence first hp top owns X(proj1 Dc)H(proj1 Span)Dom Byte Cover _).
intros os fs ws B T W Gr a Cell;destruct(Cover hp os fs ws H B T W Gr a Cell)as(b&k&J&WordAt);exact(Keep b k a J WordAt).
+exact(YewK s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dc H P Al Span Cover Ic(fun k I=>G k ltac:(cbn in I|-*;tauto))Dom Byte Keep).
+split;[|exact Wc].
destruct Dc as(_&h&ps&rs&zs&os&fs&ix&Ptr&_&_&_&_&_&_&Name&_&_&Ready&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros q N R;rewrite G,Name in N by(cbn;tauto);injection N as E.
pose proof(Move ix Ready(fun b k a J=>Keep b k a(Ic ix Name Ready b k J)))as Rt.
assert(ix=q)by(exact(Ya8 t top top ix q(YaQ t top ix Rt)(YaQ t top q R)E)).
subst q;exact(Ic ix Name Ready).
Qed.
End QbpF.
Module QbpG.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QbpF QbW Qzv Qat Qci QT Qag Qaw QbS Qan Qah QgF QQ QcR Qac Qai Q6B Qaq QJ Qab Qcr QY Qar Qau QG Qar6 Qb9f QasI Qae Qad.
Open Scope N_scope.
Local Abbreviation Yhz:=(YhT true).
Import panLang.
Definition Yh0p {F}(s:state 64 F)hp(X:word 64->N->Prop)b len:=X b len \/exists st,FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq st)) /\ YaC s hp st/\YV st b len.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ydz8.
Local Example storage_witness_frame_keys:forallb(fun k=>forallb(Qag.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Ycs) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;Yaf true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh0q input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->Yh0n s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X -> (forall b n,Yh0p s hp X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) ->YFF s(Yh0p s hp X) ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall y top,Yl y=Yl t ->Yn y top ->Yh0n y top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns Decl start Sys At U Pair H Al Low Limit Nib Ready Bounds Cache Run Time y endp Exit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yab _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YhV Ycs s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
assert(Range:YgD s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(Ycs,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al').
unfold Yn in P;rewrite P in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false;Yaf true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Ycs,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,Yh0p s hp X b n ->YA b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B&Size&End&Sponge&Nibbles);pose proof W as(L&E).
apply(Yf39 input ctxt s0 k sys s t ret nib hp a lower(Yh0p s hp X)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(top=endp).
{ change(Yn(Yl y)endp)in Heap;rewrite Exit in Heap;change(Yn t endp)in Heap.
unfold Yn in Heap;rewrite P in Heap;now injection Heap. }
subst endp.
refine(Yh0o s y hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X Ms H Heap Al' Span Ready _ _ _ _ _).
- intros name In;rewrite(f_equal(fun z=>FLOOKUP(globals z)name)Exit:FLOOKUP(globals y)name=FLOOKUP(globals t)name);exact(Names name In).
- exact(eq_trans(f_equal(@memaddrs 64 _)Exit)D).
- exact(eq_trans(f_equal(@be 64 _)Exit)Byte).
- intros b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_introl J)C)).
- intros st N R b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_intror(ex_intro _ st(conj N(conj R J))))C)).
Qed.
End QbpG.
Module QbpH.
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
Import QaC Qbp4 Qat QT QU QbS QboW QQ Q6B QJ Qab SiteTracker.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
Import Qbp5 Qbp6 Q8E Qew QbC Qaa ProtectedGlobal.
Import Qbp9 QbpA Qbp0 Qqa QbA Qbk QZ Qau.
Theorem Yh0r {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Cache:=fun u=>Yh0I u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item in mapped s ->Ya s(strlit "addr")addr ->w2n ws+40<=w2n bs ->FLOOKUP(globals s)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YnD s tx addr ->Cache s ->reached index_body s Ycs y ->Cache y.
Proof.
intros owns Cache M Key Low KB Before After Ix C At.
assert(Frame:forall a b,mapped a ->Yl b=Yl a ->Cache a ->Cache b).
{ intros a b Ma E Ca.
exact(Yh0Z a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item Ma Ca Before After Low(f_equal(@globals 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E) (fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(Yh0U s y addr(proj1 M)Key At)as(x&en&fin&rv&L&Entry&Addr&Run&Exit).
pose(P:=fun u=>mapped u/\YnD u tx addr/\Cache u).
assert(Px:P x).
{ refine(Yh0W s x buf P M KB _ _(conj M(conj Ix C))L).
- intros a b E(Ma&Ia&Ca).
refine(conj _(conj(YgzP a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(Yl b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev(_&Ia&Ca).
destruct(YMe a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(YgzQ a b bs tx msg fence first owns buf addr(proj1(proj2(proj2 Ca)))Buf After Ia D Words)as Ib.
refine(conj Loc(conj(YI _ _ _ _ Ev Ma)(conj Ib(Yh0Z a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item Ma Ca Before After Low _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx&I&Cached).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y(YI _ _ _ _ Run Me)Exit).
pose proof(proj1(proj2(proj2 Ce)))as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo en bs _ _ YaJ Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YpK en fin bs(Yq q)rv(proj1 Me)Bs Slot Run)as(u&z&ret&key&Eu&Ez&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Eu;exact Me).
apply(Frame z fin(YI _ _ _ _ Body Mu)Ez).
destruct(YgzP x u tx addr(eq_trans Eu Entry)I)as(aw&Cell&Index).
assert(D:Yj u bs 72=Word(Yq q))by(change(Yj(Yl u)bs 72=Word(Yq q));rewrite Eu;exact(proj2 Slot)).
exact(Yh0a u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item(Yq q)aw addr ret Mu(Frame en u Me Eu Ce)D Cell Index T K V Body).
Qed.
End QbpH.
Module QbpI.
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
Import QaC QcC Qbp4 Qat QT QU QbS QboW QQ Q6B QJ Qab Q4N Qfi Qar SiteTracker Qcx.
Open Scope N_scope.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Parameters.
Import Qbp5 Qbp6 Q8E Qew QbC Qaa ProtectedGlobal Qb7k.
Theorem Yh0s {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped s ->Ya s(strlit "addr")addr ->sourceBase<=w2n ws ->FLOOKUP(globals s)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Tables s ->YnD s tx addr ->YbY s bs ws item ->reached index_body s Ycs y ->YbY y bs ws item/\Tables y.
Proof.
intros owns Tables M Key Low KB Before After Ts Ix C.
apply(Yh0V s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item M Key Low).
intros x L.
pose(P:=fun u=>Tables u/\YnD u tx addr/\YbY u bs ws item).
refine(Yh0W s x buf P M KB _ _(conj Ts(conj Ix C))L).
- intros a b E(Ta&Ia&Ca).
refine(conj(YrX a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Ta)(conj(YgzP a b tx addr E Ia)_)).
change(YbY(Yl b)bs ws item);rewrite E;exact Ca.
- intros p a b Piece Ma K Ev(Ta&Ia&Ca).
destruct(YMe a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
destruct(Yexy a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Before After Ta Ev)as(Tb&_&_).
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
pose proof(YgzQ a b bs tx msg fence first owns buf addr(proj1 Ta)Buf After Ia D Words)as Ib.
refine(conj Loc(conj Tb(conj Ib(YiR a b bs bs ws item Ca(N.le_refl _)_ D B _)))).
+refine(ProtectedGlobal.globals_check_sound(strlit "ws")_(YvL _ 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+intros c len z Seg W;apply Words;destruct(YlB a bs ws item Low Ca c len Seg)as(_&_&End).
unfold YA in W;left;lia.
Qed.
End QbpI.
Module QbpJ.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC Qat Qbh QaL Qar Qau.
Open Scope N_scope.
Import panLang.
  Definition Yh0t {F}(s:state 64 F)msg(hp:word 64)ix:= (forall p k,YV ix p k ->YU msg 176 p k) /\ forall ws q,List.Forall2(YaU s msg)message_access_rows ws ->List.In q ws ->Ybj s hp q ->Yau(YV q)ix.
End QbpJ.
Module QbpK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qmq QbpJ Qbp1 QboC QbpB QbOJ QbW Qat Q70 QbS QzB Qk3 QjQ QVA QaQ Qar Qau QzN QayG Qae Qa7.
Open Scope N_scope.
Import alignment.
Definition Yh0u {F}(s:state 64 F)msg:=forall h st,Yn s h ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq st)) ->YaC s h st ->Yh0t s msg h st.
Theorem Yh0v {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n bs<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->YkK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YjC s bs tx buf arr ->Yh0u s msg ->Yh0L s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->exists st,Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros owns A B T(Base&_& (Pair&_) &_)Prot Warm Route.
set(High:=fun p k=>YV item p k/\w2n msg+176<=w2n p).
assert(Pack:Yk9 pl bs msg item/\ YZ s bs tx msg fence first High/\ (forall h st,Yn s h ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq st)) ->YaC s h st ->w2n arr+128<=w2n(Yq st) ->Yau(YV st)item) /\ (forall h ix,Yn s h ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->Yau High ix) /\ YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygz0 s bs dir packet X item)).
{ destruct Route as[(Low&_&_&_&Start&Ready)|( (kb&Prefix) &Loc&Live&Index&Reg)].
- destruct Base as(Runtime&h&ps&rs&zs&os&fs&ix&P&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Extra) &Last).
assert(Loc:forall p k,YV item p k ->w2n pl+64<=w2n p/\w2n p+k<=w2n bs).
{ intros p k Seg;pose proof(YQK s bs item Ready p k Seg).
destruct Ready as(Base&_&Str&C);pose proof(YhH s bs _ _ _ _ C Base Str p k Seg);lia. }
pose proof Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_).
split;[intros p k J;left;exact(Loc p k J)|split].
+refine(YdZ s bs tx msg fence first owns High _ Runtime).
intros p k(J&L);pose proof(Loc p k J);lia.
+split;[|split].
*intros hp st H N S LowSt b len p k I J;pose proof(Loc p k J);pose proof(YQK s hp st S b len I);right;lia.
*intros hp q H N S p k b len(J&L);pose proof(Loc p k J);lia.
*split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Extra|]]|exact Last].
intros p k J;left;exact(proj2(Loc p k J)).
- split;[exact Loc|split;[|split;[|split;[|exact Reg]]]].
+refine(YdZ s bs tx msg fence first _ High _(YFS s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)).
intros p k(J&_);right;right;exact J.
+intros h st H N S _ b len p k I;apply(Live b len p k);right;exists h,st;auto.
+intros h ix H N R p k b len(J&L)I;pose proof(Index h ix H N R p k J L b len I);unfold YU in*;lia. }
destruct Pack as(Loc&Cache&Gap&Index&Runtime&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat& (_&st&Named&Size&Live&Cover) &Far) &Last).
destruct(Prot h os fs st H Bl Tr(fun q I=>proj1(proj1 G q I))Named Live)as(Low&Away&Buf).
destruct(Warm h st H Named Live)as(Msg&Rows).
pose proof Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_).
exists st;refine(conj Named(conj Size(conj _(conj Loc(conj(Gap h st H Named Live Low)(conj _ _)))))).
- intros hp P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact Live.
- intros p k[J|(_&L)];[|unfold YU;lia].
pose proof(YQK s h st Live p k J).
split;[lia|split;[exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))J)|]].
exact(conj(Msg p k J)(Buf buf 64 p k(conj eq_refl eq_refl)J)).
- split.
+assert(Ext:YZ s bs tx msg fence first(fun b n=>owns b n \/YV st b n)).
{ refine(Yf0N s bs tx msg fence first owns(YV st)Runtime _ _).
*intros hp old fresh warm P Block Tx W Group q I.
assert(hp=h)by(unfold Yn in H,P;rewrite H in P;now injection P);subst hp.
apply YCG;pose proof(proj1(proj1 Group q I))as Q.
apply in_app_or in I as[J|J];[|exact(Rows warm q W J Q)].
destruct(Prot h old fresh st H Block Tx(fun r L=>proj1(proj1 Group r(in_or_app _ _ _(or_introl L))))Named Live)as(_&Peers&_).
intros b len p k S;apply(Peers b len p k);right;right;exists q;auto.
*intros b len I;destruct Live as(BaseSt&_&Str&C);pose proof(YhH s h _ _ _ _ C BaseSt Str b len I).
split;[lia|split;[lia|intros hp P;unfold Yn in H,P;rewrite H in P;injection P as<-;lia]]. }
refine(YdZ s bs tx msg fence first _ _ _(Yrg s bs tx msg fence first _ High Ext Cache)).
intros b len[I|[I|I]];[left;now left|left;now right|now right].
+exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
*intros p k[J|(J&L)];[exact(Cover p k J)|destruct(Far p k J)as[U|(_&C)];[lia|exact C]].
*intros q N S p k b len[J|J]I;[|exact(Index h q H N S p k b len J I)].
pose proof(Pair h q st H N Named S Live b len p k I J);unfold YU in*;lia.
Qed.
End QbpK.
Module QbpL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJW Qb2 QT Qag Qav Qah Qa8 QQ Qac Qai Qdh QJ Qb0 QY Qau QG QnX.
Open Scope N_scope.
Local Example Yh0w:keeps_key(strlit "ws")Ynm YaO=true/\ keeps_key(strlit "bs")Ydu YaO=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem Yh0x input ctxt s0 k sys lower p en bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys p en ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n bs/\Ya5 start ws.
Proof.
intros D start Sys At Cut U P B W.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Sys Cut U P)as(b&h&w&base&bo&item&Root&To&_&_&Bs&Older&Work& (Ws&_&_&Low&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
pose proof(reached_trans _ _ _ _ _ _ To At)as Path.
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)_ _ _ _ Code(proj1 Yh0w)Path)),Ws in W.
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Code(proj2 Yh0w)Path)),Bs in B.
injection W as<-;injection B as<-.
split;[|exact Work].
specialize(Older(Yq item)88(or_introl(conj eq_refl eq_refl)));lia.
Qed.
End QbpL.
Module QbpM.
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
Import lemmas.
Import Parameters.
Import alignment.
Import QTP QaC Qbk QZ Qbh Qay1 Qau Qlr QboO Qa0.
Open Scope N_scope.
Lemma Yh0y {F}(s t:state 64 F)bs tx msg os fs ws q:List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->List.NoDup(map Yq((os++fs)++ws)) ->Ycd(YgzC s bs tx msg)s t ->List.In q ws ->YQZ s t(Yq q).
Proof.
intros Bl Tr Wa ND Peer I a C.
apply(Peer(Yq q)88 a);[|exact C].
left;right;right;right;exists q;split;[reflexivity|split;[reflexivity|split]].
- destruct(YEH _ _ _ 6%nat YaJ Bl eq_refl)as(r&At& ((_&Slot) &_)).
change(Yj s bs 72=Word(Yq r))in Slot.
rewrite Slot;intro E;injection E as E.
rewrite map_app in ND;apply(NoDup_app_disj(map Yq(os++fs))(map Yq ws)ND(Yq r)).
+apply in_map;apply in_or_app;left;eapply List.nth_error_In;exact At.
+rewrite E;apply in_map;exact I.
- left;exists os,fs,ws;split;[exact Bl|split;[exact Tr|split;[exact Wa|apply in_or_app;now right]]].
Qed.
End QbpM.
Module QGF.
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
Import lemmas.
Import Parameters.
Import alignment.
Import QaC QbW QeV QZ Qb3X Qbh Qcv Qfi QVq QZA Qbi QaL Qay1 QaQ QQf Qar Qau Qbos QzN QboD QboO QaT Qae.
Open Scope N_scope.
Definition Yh0z {F}(s:state 64 F)msg ix:= (forall p k,YV ix p k ->YU msg 176 p k) /\ forall ws q,List.Forall2(YaU s msg)message_access_rows ws ->List.In q ws ->forall p k,YV ix p k ->YU(Yq q)88 p k.
Lemma Yh10 {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first hp ix owns:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->88<=w2n bs ->YjC s bs tx buf arr ->YsU s bs ->Yn s hp ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->YaC s hp ix ->Yh0z s msg ix ->Yau(Yu5(YgzC s bs tx msg)buf)ix.
Proof.
intros(Runtime&h&parts&records&zones&old&fresh&ac&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest)Low Prot(Pair&_)Hp Named Live(Msg&Warm).
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct(YAc s bs tx msg fence first hp owns Runtime Hp)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
assert(Rd:forall q,List.In q(os++fs) ->Ybj s hp q).
{ intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I)))). }
destruct(Prot hp os fs ix Hp Bl Tr Rd Named Live)as(_&Away&Buf).
intros b len p k[Peer|Buffer]Seg;[|exact(Buf b len p k Buffer Seg)].
destruct Peer as[Row|(h&q&R&Slot&Piece)].
- destruct(Ygz2 s bs tx msg os fs ws ac b len Bl Tr Wa Name Row)as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I& -> & -> &_)]]]].
+pose proof(Away(n2w 88)(w2n bs+80-88)p k(or_introl(conj eq_refl eq_refl))Seg)as E.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in E;lia.
+exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))Seg).
+exact(Msg p k Seg).
+exact(Pair hp ac ix Hp Name Named Ready Live _ _ p k(or_introl(conj eq_refl eq_refl))Seg).
+apply in_app_or in I as[I|I];[apply Away;[right;right;exists q;split;[exact I|left;auto]|exact Seg]|exact(Warm ws q Wa I p k Seg)].
- destruct(YEH _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(src&At& ((_&Tx) &_)).
change(Yj s tx 32=Word(Yq src))in Tx.
assert(I:List.In src(os++fs))by(apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(Ya8 s h hp q src R(Rd src I));congruence);subst q.
apply Away;[right;right;exists src;auto|exact Seg].
Qed.
Import Qlr QbpM QbpJ.
Definition Ymh {F}(s:state 64 F)msg:=forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->YaC s hp ix ->Yh0z s msg ix/\Yh0t s msg hp ix.
Lemma Yh11 {F}(s t:state 64 F)bs tx msg fence first owns buf:YZ s bs tx msg fence first owns ->Ymh s msg ->Ygzz s t buf ->Ycd(YgzC s bs tx msg)s t -> (forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec)) ->Ymh t msg.
Proof.
intros(h&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Wa&Gr&ND&_)Prev(_&Move)Peer Words hp ix Hp Named Live.
destruct(Move hp ix Hp Named Live)as(h0&old&Ptr&Name&R&Addr&Shift&_).
assert(h0=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
destruct(Prev h old H Name R)as((M&W) &_&Whole).
split;split.
- intros b n Seg;destruct(Yeme t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I b n Seg.
destruct(Yey4 s t msg _ _ _ Wa Bind Words q I)as(v&InV&E);rewrite E.
destruct(Yeme t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(W ws v Wa InV b n Was)|left].
destruct(proj1(proj1 Gr v(in_or_app _ _ _(or_intror InV))))as(L&K&Wide&Rep).
destruct(YcF s h _ _ _ _ Rep L Wide(Yq v)88(or_introl(conj eq_refl eq_refl)))as(_&_&End);lia.
- intros b n Seg;destruct(Yeme t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I Q p k b n J Seg.
destruct(Yey4 s t msg _ _ _ Wa Bind Words q I)as(v&InV&E).
pose proof(proj1(proj1 Gr v(in_or_app _ _ _(or_intror InV))))as V.
assert(q=v)by(exact(YGU s t h hp v q V Q E(Yh0y s t bs tx msg os fs ws v Bl Tr Wa ND Peer InV))).
subst q.
destruct(Yeme t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(Whole ws v Wa InV V p k b n J Was)|left].
destruct V as(L&K&Wide&Rep).
destruct(YcF s h _ _ _ _ Rep L Wide p k J)as(_&_&End);lia.
Qed.
End QGF.
Module QbpN.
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
Import Qdr QaC QGF QbW Qzv Qat QfA QT QbS Qan Qbow QzB QasH QcR Q6B QJ Qb0 Qfi Qk3 Qas3 QMw QN Qar Qau QG QayP Qlr QzN QayG QasI Qae Qcx QRE Qboc.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Definition Yh12 {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)(X:word 64->N->Prop)sources:Prop:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in Ymh en msg/\ forall hp r,Yn en hp ->Ypj en hp bo bo bs r ->exists ws item, (forall u hp,reached index_body en Ycs u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFF u X/\YjX u bs tx msg owns X/\ Yxn u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a)) /\ (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\YBc u hp buf X/\YjX u bs tx msg owns X/\ Yxn u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq ix)) ->YaC u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a)) /\ (forall before mid q,reached index_body en Ycs before ->Ypj before mid bo bo bs q ->Yq q=Yq r ->YFF before(YF8 bs q)) /\ sourceBase<=w2n ws/\ YbY en hp ws item/\ (w2n ws+40<=w2n bs/\Yh08 en hp bs tx arr buf msg dir packet X(YvB en sources)r item) /\ Ya5 start ws.
Theorem Yh13 {F}(start mid en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in code start=Yi ->reached QG.entry_call start YbH mid ->reached YbH mid index_body en ->88<=w2n bs ->YkK en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YjC en bs tx buf arr ->Yh12 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources ->YUA start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB en sources).
Proof.
intros owns Code Root Hit Low(Reg&Cov&Sep&Floor)Prot(Warm&Inputs)hp r ix H Ret Name Size Live.
destruct(YeMF start mid en Code Root Hit)as(caller&addr&slot&_&_&_&A&S&_).
destruct(Inputs hp r H Ret)as(ws&item&Suffix&Alloc&Sites&WsLow&WC& (Before&Safe) &Work).
exists addr,slot,ws,item.
refine(conj A(conj S(conj Suffix(conj Alloc(conj Sites(conj WsLow(conj WC(conj(conj Before Safe)(conj _(conj Work _)))))))))).
- intros b len p w Seg Piece.
pose proof(YQK en hp ix Live b len Seg).
pose proof(Floor hp ix H Name Live).
destruct Safe as[Bound|(_&_&_&Cover&_)].
+right;specialize(Bound p w Piece);lia.
+exact(Cover b len ltac:(lia)(or_introl(or_intror(ex_intro _ hp(ex_intro _ ix(conj H(conj Name(conj Live Seg)))))))p w Piece).
- exact(Yh10 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first hp ix owns(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)Low Prot Sep H Name Live(proj1(Warm hp ix H Name Live))).
Qed.
End QbpN.
Module QbpO.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdr QaC QbW Qat QT QbS QRE QMw Qar Qau QfD Qae Qa7.
Open Scope N_scope.
Import panLang.
Import Qboz.
  Definition Yazc(pl:word 64) (lo:N) (p:word 64) (len:N):=lo<=w2n p/\len=24/\w2n p+24<=w2n pl+64.
Lemma Yh14 pl lo r(X:word 64->N->Prop): (forall p k,YV r p k ->w2n pl+64<=w2n p) ->Yau X r ->Yau(fun p k=>X p k \/Yazc pl lo p k)r.
Proof.
intros Hi Old p k b n[H|H]B;[exact(Old p k b n H B)|].
left;unfold Yazc in H;pose proof(Hi b n B);lia.
Qed.
Local Lemma Yh15 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):Yxn s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->Yxn s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.
Lemma Yh16 {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)P(lo:N) (wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s hp ->Y6m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->88<=lo ->lo<=w2n pl ->w2n bs<=w2n hp -> (forall a,wanted a ->Ygt pl bo a \/Yazc pl lo a 24) -> (forall Y,P Y ->P(fun p k=>Y p k \/Yazc pl lo p k)) ->exists X,P X/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\lo<=w2n b/\YU b len buf 64) /\ YjX s bs tx msg owns X/\ Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YA b n a).
Proof.
intros owns L A B O K T F0 Hp PropY Base Low Top Widen Extend.
destruct(Yh0H s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P L A B O K T F0 Hp PropY)as(Y&PY&Bounds&Look&RC&Ix&Early).
exists(fun p k=>Y p k \/Yazc pl lo p k);split;[exact(Extend Y PY)|].
split.
- intros p k[C|C].
+destruct(Bounds p k C)as(H&I&J&D&E);exact(conj H(conj I(conj J(conj(N.le_trans _ _ _ Low D)E)))).
+unfold Yazc in C;repeat split;try lia;left;lia.
- split.
+intros h os fs ws H R S U G a Rg.
destruct(Look h os fs ws H R S U G a Rg)as(b&k&J&V).
exists b,k;exact(conj(or_introl J)V).
+split;[exact(Yh15 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y(fun p k=>Y p k \/Yazc pl lo p k)RC(fun b len C=>or_introl C))|].
split;[intros r N R p k B0;left;exact(Ix r N R p k B0)|].
intros a W;destruct(Widen a W)as[H|H].
*destruct(Early a H)as(b&k&J&V);exists b,k;exact(conj(or_introl J)V).
*exists a,24;split;[right;exact H|unfold YA;lia].
Qed.
End QbpO.
Module Q6V.
Import Qbp2 QCr Qtr QbpE QbpB QbpF QbpG Qa7 QbpH Qbp1 Qah QbpI QboW Qew QU QQ Qac Qbp0 QbpK Qboy Qa9 Qay QwL QbpL.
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
Import Qdr QaC QGF Qat QfA QT QbS Qan Qbow QzB QasH QcR Q6B QJ Qk3 Qas3 Qau QG QayP Qlr QzN QayG Qae Qcx Qboc.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QY Qbk Qboz QfD QbOB QbpN Qm0 Qd2 QaW Qai QaQ Qay1 Qcv Qcy QVq QZ Qae.
Lemma Yh17 {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix fence first mid q:YZ s bs tx msg fence first owns ->Yn s hp ->Ypj s mid bo bo bs q ->forall b len,YF8 bs q b len ->Yh0D s hp bs tx msg pl bo owns dir parts records zones ix b len.
Proof.
intros R H(_& (_&Field) &_&_&_&Ready&_)b len[B|Seg];[left;exact B|].
destruct(YAc s bs tx msg fence first hp owns R H)as(os&fs&ws&Bl&Tr&Wa&Gr&_).
destruct(YEH _ _ _ 6%nat YaJ Bl eq_refl)as(dst&Ar& ((_&Dst) &_)).
change(Yj s bs 72=Word(Yq dst))in Dst.
assert(J:List.In dst((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact Ar).
assert(q=dst)by(apply(Ya8 s mid hp q dst Ready(proj1(proj1 Gr dst J)));congruence);subst q.
do 7 right;exists os,fs,ws,dst;auto 8.
Qed.
Definition Yh18 {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources:=exists ws item,Yh0N en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Import QbpO QdV Qan.
Definition scan_words {F}(start:state 64 F)pl bo(a:word 64):=Ygt pl bo a \/ (w2n a+24<=w2n pl+64/\w2n YG<=w2n a/\ forall nib,FLOOKUP(globals(YcG start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n a).
Lemma Yh19 {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item lo:w2n pl+64<=w2n bs ->w2n bs<=w2n arr ->Yn s h ->Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->w2n bs<=w2n h/\ (forall Y,YBc s h buf Y/\Yau Y item/\Yau(YV st)item ->YBc s h buf(fun p k=>Y p k \/Yazc pl lo p k) /\ Yau(fun p k=>Y p k \/Yazc pl lo p k)item/\Yau(YV st)item).
Proof.
intros PL BA H(N&_&S&Loc&_&Order& (hp&_&_&_&P&_&_&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp=h)by(unfold Yn in H,P;rewrite H in P;now injection P);subst hp.
split;[lia|].
intros Y((q&Name&Size&Ready&Away) &Old&Gap).
assert(st=q)by(apply(Ya8 s h h st q(YaQ s h st(S h H))(YaQ s h q Ready));rewrite Name in N;now injection N).
subst q;split.
- exists st;split;[exact Name|split;[exact Size|split;[exact Ready|]]].
intros b len p k[[I|I]|I]J.
+exact(Away b len p k(or_introl I)J).
+left;unfold Yazc in I;pose proof(Order p k(or_introl J));lia.
+exact(Away b len p k(or_intror I)J).
- split;[apply(Yh14 pl lo item Y);[|exact Old]|exact Gap].
intros p k Seg;specialize(Loc p k Seg);lia.
Qed.
Theorem Yh1A input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->Ydf en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybt=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\YnD en tx addr) ->YjC en bs tx buf arr ->YlS en bs bo buf(Ydd sources) ->YkK en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X -> (Ymh en msg/\Yh18 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources) ->Yh12 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord KeyBound Workspace KB(addr&Key&ArgIx)Prot Peers LoopU(Heads&ws&item&Geometry).
split;[exact Heads|].
intros hp r H Ret.
assert(World:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ destruct Geometry as[(_&W&_)|((h0&_&W&_) &_)];exact W. }
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh0x input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n YG)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(Yh0O en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia)Prot Peers H Ret Geometry)as Route.
destruct(Yh0v en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Route)as(st&Res).
pose proof(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LoopU))as Initial.
assert(Floor:w2n bs<=floor)by lia.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(Yh0M en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Route)as(Entry&Cases).
destruct(Yh0C en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r Workspace Ord KeyBound ltac:(lia)ArrFloor A K H Ret Entry)as(WC&Safe).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N)as N0.
set(low:=N.max(w2n nib+64)(w2n YG)).
assert(LL:88<=low)by(unfold low;change(w2n YG)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
assert(Wide:forall a,scan_words start pl bo a ->Ygt pl bo a \/Yazc pl low a 24).
{ intros a[I|(Hi&Sp&Lo)];[now left|right;unfold Yazc,low;specialize(Lo nib N);lia]. }
assert(LocAll:forall p k,YV item p k ->w2n pl+64<=w2n p).
{ pose proof Res as(_&_&_&Loc&_&_& (hp1&_&_&_&_&_&_&Bt&Tf&Fm&_) &_).
intros p k0 J;specialize(Loc p k0 J);lia. }
assert(Cache:forall u,reached index_body en Ycs u ->exists h,Yn u h/\YbY u h ws item/\ Y6m u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>Yau Y item)).
{ intros u Hit;destruct Cases as[(Early&Cold)|Moved].
- assert(Low:sourceBase<=w2n ws)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
destruct(Yh0s en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key Low KB ltac:(lia)K Initial ArgIx Cold Hit)as(C&Tables).
exact(Yh0K u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor L Early C Tables).
- exact(Yh0J u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor(Yh0r en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key End KB ltac:(lia)K ArgIx Moved Hit)). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n YG)with 2701132496 in Low;unfold sourceBase;lia|exact(conj WC(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Cache u Hit)as(top&Ptr&Ready&Regions).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top&_&_&_&P0&_&_&Bt0&Tf0&Fm0&Mf0&Fh0&_).
assert(top=h)by(unfold Yn in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(Yh16 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu Regions LL LP ltac:(lia)Wide(fun Y=>Yh14 pl low item Y LocAll))as(Y&Away&Bounds&Look&RC&Ix&Early).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(Yj3 input ctxt s0 k sys Ycs u D Sys Site)as Eq.
unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top&os&fs&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(YDJ input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(Yh0m en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx Res Hit)as[(Here&_)|(before&last&v&Seen& (Before&_) &Run&Exit)].
+destruct(Yh19 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)Hu Here)as(TopLow&Widen).
destruct(Yh16 u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Hu(Yh0d u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here)LL LP TopLow Wide Widen)as(Y& (Live&_) &Bounds&Look&RC&Ix&Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+destruct(Cache before Seen)as(top&Ptr&Ready&_).
destruct(Yh19 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia)Ptr Before)as(TopLow&Widen).
destruct(Yh16 before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low(scan_words start pl bo)L PL B O A K Floor Ptr(Yh0d before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before)LL LP TopLow Wide Widen)as(Y& (Live&Away&Gap) &Bounds&Look&RC&Ix&Early).
destruct Before as(Named&Size&St&Loc&_&Order& (hp0&_&_&_&P&Al&Lim&Bt&Tf&Fm&Mf&Fh&_) &_).
assert(hp0=top)by(unfold Yn in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,Yh0p before top Y b len ->Y b len \/YV st b len).
{ intros b len[C|(q&Nq&Rq&S)];[now left|right].
assert(st=q)by(apply(Ya8 before top top st q(YaQ before top st St)(YaQ before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(Yj3 input ctxt s0 k sys Ycs before D Sys Site)as Eq.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(Yh0q input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y(scan_words start pl bo)D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq)_ _ _ Run _ u h Exit Hu).
*split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
*intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base&_&Str&R).
pose proof(YhH before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
*refine(YDJ input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
*rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Cache u Hit)as(h&Hu&Ready&Runtime&top&ps&rs&zs&os&fs&ix&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&R&Apart&Scratch&Safe0&Fl&Bound&Reg& (Heat&Protect) &Last).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top&os0&fs0&ws0&Ptr&_&Limit&_).
assert(top=h)by(unfold Yn in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
refine(YDJ input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(Yh17 u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Q6V.
Module Qqb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qoh Qhb QyE Q6V QbOJ QbW Qat QeJ QZ QT QbS Qaa Qbow QzB QaK QJ QCB Qk3 QaQ Qar Qau QwL Qlr Qae Qa7 Qcx.
Open Scope N_scope.
Import alignment.
Import Parameters.
  Definition Yhy {F}(s:state 64 F)ws bs pl msg(X:word 64->N->Prop)item:=w2n pl+64<=w2n ws/\Ych s ws bs/\ Yao s ws 32(Yq item) /\Yav item=32/\ w2n ws+40<=w2n(Yq item) /\(exists h,YaC s h item) /\ Yk9 pl bs msg item/\forall b len,YdI msg item b len ->X b len.
Lemma Yh1B {F}(s t:state 64 F)ws bs pl msg X item:88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->Yhy s ws bs pl msg X item ->Yhy t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yj in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(YrD s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yj;rewrite Early;[exact Slot|rewrite Yo by(pose proof(w2n_lt bs);lia);lia|rewrite Yo by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(Yf3 s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P&E)|A].
+unfold YA in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.
Lemma YVS {F}(s:state 64 F)ws bs pl msg X item(top:word 64):Yhy s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n bs<=w2n top ->(forall b len,X b len ->w2n b+len<=w2n top) ->YbY s top ws item.
Proof.
intros(_&_&Slot&Size&Older& (h&L&W&Wide&Min&Ak&An&Ao&End&Shape) &Loc&High)Name Fit Bound.
refine(conj Name(conj Slot(conj Size(conj Older(conj L(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj _ Shape)))))))))))).
set(a:=table_arrays_at item).
assert(J:YV item(array_order a)((Yc9 a+1)*8))by(right;right;right;auto).
destruct(Loc _ _ J)as[(_&E)|A];[exact(N.le_trans _ _ _ E Fit)|exact(Bound _ _(High _ _(conj J A)))].
Qed.
Import SourceSemantics.
Lemma Yh1C {F}(s t:state 64 F)ws bs pl msg tx buf arr owns X item:w2n bs<=w2n arr+128 ->88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->Ydf s bs tx buf arr msg owns X ->Yhy s ws bs pl msg X item ->Yhy t ws bs pl msg X item.
Proof.
intros A L D B Keep(_&_&Prefix&_).
refine(Yh1B s t ws bs pl msg X item L D B Keep _).
intros a Start End;apply(Keep _ _ a Prefix);unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma Yh1D {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X item h:YkK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yhy s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yn s h ->YbY s h ws item.
Proof.
intros((Runtime&top&ps&rs&zs&os&fs&ix&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&registry&regions& ((_&XS&_) &_) &_) &_) &_) &_)Data Name H.
assert(top=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Runtime as(h0&_&_&_&P&_&_&Bt&Tf&Fm&Mf&Fh&_).
assert(h0=h)by(unfold Yn in P,H;rewrite H in P;now injection P);subst h0.
refine(YVS s ws bs pl msg X item h Data Name ltac:(lia)_).
intros b len I;exact(proj1(proj2(proj2(XS b len I)))).
Qed.
Theorem Yh1E {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YkK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yhy s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> (forall p k,YdI msg item p k -> (forall b len,YvB s sources b len ->YU b len p k) /\ forall h ix,Yn s h ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->forall b len,YV ix b len ->YU b len p k) -> ((exists p k,YdI msg item p k) ->YZ s bs tx msg fence first(YdI msg item) /\ YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>Yms X s dir packet h ps rs zs/\ forall p k,YdI msg item p k ->YcI ps rs zs p k)) ->Yh18 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Gap More.
pose proof Data as(PW&_&_&_&_&_&Loc&High).
exists ws,item;destruct(classic(exists p k,YdI msg item p k))as[SomeHigh|NoneHigh].
- destruct(More SomeHigh)as(Rt&Runtime&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Index&Width&Lo&R&Apart&Scratch&Safe&Floor&Bd&Regions& (Heat&Reg&Protect) &Last).
right;split;[exists h;exact(conj H(Yh1D s ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X item h Loop Data Name H))|].
refine(conj Loc(conj Rt(conj Gap(conj Runtime _)))).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Reg|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_&E)|A];[now left|right].
exact(conj(High p k(conj J A))(Protect p k(conj J A))).
- left;split;[exact PW|].
refine(YVS s ws bs pl msg(fun _ _=>False)item bs _ Name(N.le_refl _)ltac:(intros b k K0;contradiction)).
destruct Data as(_&Placed&Slot&Width&Older&Live&_).
refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Live(conj Loc _))))))).
intros p k J;apply NoneHigh;exists p,k;exact J.
Qed.
Import Qab.
Lemma YQN {F}(s t:state 64 F)ws bs pl msg X item:88<=w2n pl ->Yl t=Yl s ->Yhy s ws bs pl msg X item ->Yhy t ws bs pl msg X item.
Proof.
intros Low E;refine(Yh1B s t ws bs pl msg X item Low(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)_ _).
- intros b len a _ _;exact(f_equal(fun z=>memory z a)E).
- intros a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qqb.
Module QbpP.
Import Qeg.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaD Qqb QyE Qzv Q8E QasP Qew QT Qb7Z QU QwM QaN QQ QKI Qac QJ Qab Qfn QN Qa1 Qar QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation Yp1:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Definition Yh1F(s t:state 64 F):=memaddrs t=memaddrs s/\be t=be s/\ forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Definition Yh1G(t:state 64 F)rv:=exists u last,reached index_body en(YhT true)u/\Ya u(strlit "kb")buf/\ evaluate(YhT true,u)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\clock t=clock last.
Local Definition complete p:=forall s t rv,reached index_body en p s ->Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Yh1F s t \/Yh1G t rv.
Local Lemma complete_key p q:YBw p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaE _ _ _ _ _ Fall Run)as(u&Put&Tail).
destruct(YMe s u buf p Piece(proj1 Ms)K Fit Put)as(Loc&Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))ltac:(unfold Ya;rewrite Loc;exact A)ltac:(unfold Ya;rewrite Loc;exact K)Tail)as[(D&B&Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom&_&Byte&_).
split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.
Local Lemma complete_lookup retshape args g e:complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yrd true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YwX(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Ye4r _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
exact(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(Ye4p true index_body en pre last addr buf rv(proj1 M)Visit ltac:(unfold Ya;rewrite Loc by discriminate;exact A)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Body)as(g0&mid0&u&z&val0&_&_&_&_&AtU&_&KB&Alloc&Ez&Cz&_).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.
Theorem Yh1H t rv:Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->Yh1F en t \/Yh1G t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
change(FLOOKUP(globals en)Ybt=Some x)in Read;rewrite Key in Read;injection Read as<-.
assert(Ex:Yl t=Yl last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q); [|destruct(P st last rv Visit ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity])Tail)as[(D&B&Keep)|(u&z&Au&Ku&Ev&Ez&Cz)]]end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold YBw;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj D(conj B Keep)).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.
Lemma YwM {F}(s:state 64 F)ws bs pl msg X(Y:word 64->N->Prop)item:Yhy s ws bs pl msg X item -> (forall b len,YdI msg item b len ->X b len ->Y b len) ->Yhy s ws bs pl msg Y item.
Proof.
intros(P&C&S&W&O&R&L&High)Ext.
refine(conj P(conj C(conj S(conj W(conj O(conj R(conj L _))))))).
intros b len J;exact(Ext b len J(High b len J)).
Qed.
Lemma Yh1I {F}(s t:state 64 F)ws bs pl msg X item buf:88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->Yhy s ws bs pl msg X item ->Yh1F buf s t ->Yhy t ws bs pl msg X item.
Proof.
intros L A B Data(Dom&Byte&Words).
pose proof Data as(_&_&_&_&_&_&_&High).
refine(YwM t ws bs pl msg(YdI msg item)X item _(fun b len J _=>High b len J)).
refine(Yh1B s t ws bs pl msg _ item L Dom Byte _ _(YwM s ws bs pl msg X(YdI msg item)item Data(fun b len J _=>J))).
- intros b len a(_&M0)C;apply Words;right;unfold YA in C;lia.
- intros a _ E;apply Words;left;lia.
Qed.
Theorem Yh1J {F}(en t:state 64 F)ws bs pl msg X item addr buf rv:mapped en ->88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->Yhy en ws bs pl msg X item ->Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) -> (forall u last,reached index_body en(YhT true)u ->Ya u(strlit "kb")buf ->evaluate(YhT true,u)=(Some(panSem.Return rv),last) ->Yl t=Yl last ->clock t=clock last ->exists next,Yhy last ws bs pl msg(Yg0 en t X)next) ->exists next,Yhy t ws bs pl msg(Yg0 en t X)next.
Proof.
intros M L A B Data Addr Key Run Alloc.
destruct(Yh1H en addr buf M ltac:(pose proof(w2n_lt msg);lia)t rv Addr Key Run)as[Scratch|(u&last&At&K&Ev&E&Cl)].
- exists item;exact(YwM t ws bs pl msg X _ item(Yh1I en t ws bs pl msg X item buf L A B Data Scratch) (fun b len _ J=>or_introl J)).
- destruct(Alloc u last At K Ev E Cl)as(next&New);exists next;exact(YQN last t ws bs pl msg _ next L E New).
Qed.
End QbpP.
Module QbpQ.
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
Import Qqb QbpP Qab Qlr QwL.
Open Scope N_scope.
  Definition Yh1K {F}(mid u:state 64 F)bs pl msg X:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ Yhy u ws bs pl msg X item.
Lemma Yh1L {F}(mid u:state 64 F)bs pl msg X(Y:word 64->N->Prop):Yh1K mid u bs pl msg X ->(forall b len,X b len ->Y b len) ->Yh1K mid u bs pl msg Y.
Proof.
intros(L&ws&item&N&D)Ext;split;[exact L|exists ws,item].
exact(conj N(YwM u ws bs pl msg X Y item D(fun b len _=>Ext b len))).
Qed.
Lemma Yh1M {F}(mid u v:state 64 F)bs pl msg X:Yl v=Yl u ->Yh1K mid u bs pl msg X ->Yh1K mid v bs pl msg X.
Proof.
intros E(L&ws&item&N&D);split;[exact L|exists ws,item].
exact(conj N(YQN u v ws bs pl msg X item L E D)).
Qed.
Lemma Yh1N {F}(mid u v:state 64 F)bs pl msg tx buf arr owns X:w2n bs<=w2n arr+128 ->memaddrs v=memaddrs u ->be v=be u ->Ycd X u v ->Ydf u bs tx buf arr msg owns X ->Yh1K mid u bs pl msg X ->Yh1K mid v bs pl msg X.
Proof.
intros A D B W Work(L&ws&item&N&Data);split;[exact L|exists ws,item].
exact(conj N(Yh1C u v ws bs pl msg tx buf arr owns X item A L D B W Work Data)).
Qed.
End QbpQ.
Module QbpR.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qae QbC Qa0 Qde QbA QaT Qbk QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaL QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Qqa QI0 Qab QaT QU.
Import Qb7u QUc Qoq QrW QaL Qau Qay QcD QgY QaC QbC.
  Theorem Yh1O {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret(x:word 64):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yky s bs bo ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->YA(YD bs)(w2n bo-w2n(YD bs))x ->memory t x=memory s x.
Proof.
intros owns M Inv Addr Run Env K88 KBo XGap.
pose proof(proj1 Inv)as(h&os&fs&ws&Hh&_&Hlim&_&_&_&_&_&Bs&_&_&_&_&_&_&Bounds).
pose proof(proj2 Inv)as(hp&segments&records&zones&old&fresh&index&Hp&_&OldRows&_&Grp&ReadyC&_).
assert(Eh:hp=h)by(unfold Yn in Hp,Hh;rewrite Hh in Hp;injection Hp as ->;reflexivity).
subst hp.
pose proof(Env h old OldRows(fun r In=>ReadyC r(List.in_or_app _ _ _(or_introl In))(or_introl In)))as Apart.
destruct(Ybo s bs _ _ YaJ OldRows ltac:(apply List.in_or_app;right;left;reflexivity))as(pre&q&post&EqO& (Slot&_)).
assert(InOld:List.In q old)by(rewrite EqO;apply List.in_or_app;right;left;reflexivity).
assert(InAll:List.In q(old++fresh))by(apply List.in_or_app;left;exact InOld).
destruct(YpK s t bs(Yq q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ready:Ybj en h q).
{ destruct(proj1 Grp q InAll)as((LowQ&WidthQ&WideQ&ContentQ) &_).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(Yl6 s en h h(Yq q)(Yav q)(table_stride q)(table_lanes q)(table_arrays_at q)ContentQ(N.le_refl _)WidthQ eq_refl).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cellQ _ _;change(memory(Yl en)cellQ=memory s cellQ);now rewrite Entry. }
assert(He:Yn en h)by(change(Yn(Yl en)h);rewrite Entry;exact Hh).
assert(OwnBo:owns bo 72)by(left;left;left;unfold Ybz,journal_output_regions,YLV;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_&_&BoHp).
pose proof(proj1(YfH _ q)(Apart q InOld)_ _(conj eq_refl eq_refl))as Outside.
change(memory(Yl t)x=memory s x);rewrite Exit;change(memory fin x=memory s x).
rewrite(Yk7 en fin h q key(n2w 1)rv Ready He Hlim Me T K V Body(YD bs)(w2n bo-w2n(YD bs))x K88 ltac:(lia)ltac:(lia)Outside XGap).
change(memory(Yl en)x=memory s x);now rewrite Entry.
Qed.
End QbpR.
Module QbpS.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qa0 Qbh Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr Qcy QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaQ QaL QHM Q76 Qcv Qcy QI0 Q9D QdZ.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QYd Qb6T Quu Qg2 Q9D Qay Qjj Qa7 Qau.
  Theorem Yh1P {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YeZ s bs arr ->owns arr 128 ->w2n(YD bs)<=w2n arr+128 ->mapped s ->YZ s bs tx msg fence first owns ->Yzq s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaJ]) ->Yj s bs(record_offset br)=Word dst ->YemG s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YZ t bs tx msg fence first owns/\ (forall b len x,owns b len ->YA b len x ->memory t x=memory s x) /\YeZ t bs arr.
Proof.
intros BsO TxO FenceO R0 ArrO KeyArr M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin D Operand ArgD Key Val Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybo s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(YeFP s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya8 s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybj s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YemH s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeG4 s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YDf s t ret M Run)as Gl.
assert(BindPost:List.Forall2(YaU t bs)(block_rows++[YaJ])(pre++YdN target arrays::post)).
{ apply(YV8 t bs _ pre target post arrays);rewrite<-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(SepOld:forall m,List.In m old ->forall c k,YV m c k ->YU(YD bs)(Ydk(YD bs)arr)c k).
{ intros m Im c k Seg.
destruct(Yevw s s bs _ old os(fun _ _=>eq_refl)Block CatalogB m Im)as(i&Ii&Ai).
assert(Gm:Ybj s hp m).
{ assert(Im3:List.In m(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;left;exact Im).
exact(proj1(proj1 Gr m Im3)). }
assert(Emi:m=i).
{ apply(Ya8 s hp hp m i Gm(YaQ s hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp os CatalogB(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c k Seg). }
assert(InT:List.In target old)by(rewrite Old;apply in_elt).
destruct(Bounds arr 128 ArrO)as(_&_&ArrHp).
assert(RowsT:YeZ t bs arr).
{ intros hp' xs BindT ReadyT q Inq c k Seg.
destruct(Yevw t t bs _ xs _(fun _ _=>eq_refl)BindT BindPost q Inq)as(m&Im&Am).
assert(Im2:List.In m(pre++YdN target arrays::tail)).
{ apply in_app_or in Im as[Ip|[Ew|Ip]];apply in_or_app;[left;exact Ip|right;left;exact Ew|right;right;unfold tail;apply in_or_app;left;exact Ip]. }
assert(Eqm:q=m).
{ apply(Ya8 t hp' top q m(YaQ t hp' q(ReadyT q Inq))(proj1(proj1 Group m Im2)));exact(eq_sym Am). }
subst q.
apply in_app_or in Im as[Ip|[Ew|Ip]].
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;left;exact Ip)c k Seg).
- subst m;destruct Origin as[SameA|Above].
+rewrite SameA in Seg;exact(SepOld target InT c k Seg).
+pose proof(proj1(proj1 Group _ ltac:(apply in_elt)))as RN.
destruct RN as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as((Rn&Ro&_) &Rk&KN&_).
unfold YV,YIS,Yth in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
*apply(SepOld target InT);left;split;reflexivity.
*unfold YU,Ydk;change(table_arrays_at(YdN target arrays))with arrays in*.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|exact Above].
*unfold YU,Ydk;change(table_arrays_at(YdN target arrays))with arrays in*.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(YdN target arrays))with arrays in KN,Ro;lia.
*unfold YU,Ydk;change(table_arrays_at(YdN target arrays))with arrays in*.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(YdN target arrays))with arrays in KN,Ro;lia.
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;right;right;exact Ip)c k Seg). }
split;[|exact(conj W RowsT)].
exists top,(pre++YdN target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(YV8 t bs _ pre target post arrays);rewrite<-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:((pre++YdN target arrays::post)++fresh)++warm=pre++YdN target arrays::tail)by(unfold tail;repeat rewrite<-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbpS.
Module QbpT.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar QbC Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaQ QaC QHM QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N Qqa QI0 Qab QaT QU.
Import Qb7p QYd QbpS Quu Qay QcD QgY QaC QbC.
  Theorem Yh1Q {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YeZ s bs arr ->w2n(YD bs)<=w2n arr+128 ->mapped s ->YZ s bs tx msg fence first owns ->Yzq s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yiz s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YZ t bs tx msg fence first owns/\ (forall b len x,owns b len ->YA b len x ->memory t x=memory s x) /\YeZ t bs arr.
Proof.
intros owns R0 KeyArr M Gr Cat Bin Tin Sz D S Row T K V Run.
refine(Yh1P s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br dst key value ret owns _ _ _ R0 _ KeyArr M Gr Cat Bin D _ T K V Run).
- left;left;left;left;auto.
- left;left;right;auto.
- left;right;auto.
- left;left;left;unfold Ybz,journal_output_regions,YLV;right;right;right;left;left;right;right;split;reflexivity.
- right;exists tr,src;auto.
Qed.
Theorem Yh1R {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->YeZ s bs arr ->w2n(YD bs)<=w2n arr+128 ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\YeZ t bs arr.
Proof.
intros owns M Inv Addr Aw Indexed R0 KeyArr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YpK s t bs(Yq q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrX s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaJ)=Word(Yq q))by(change(Yj(Yl en)bs 72=Word(Yq q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:Yiz en aw addr)by(change(Yiz(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(Yeot en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaJ spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(Y0b en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime&Cat).
destruct(Yh1Q en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaJ spec _ aw addr(n2w 1)rv(YqI s en bs _ Entry R0)KeyArr Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_&Words&RowsF).
split;[exact(YrX fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
split;[intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell)|].
exact(YqI fin t bs _ Exit RowsF).
Qed.
End QbpT.
Module QbpU.
Import Qat Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qah Qbk QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QgU Qan QbX Qab Qbh Qau Qfq Qa7 Qar.
Import alignment.
Import QbC QbA Qde Qg5 Qhu QcR QcQ.
Import alignment.
Import Qcy Qfi QaC QaL Qat QbS Qcv QaT QbA.
Import Qb6T Quu Qoq Qbi.
  Theorem Yh1S input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YeZ en bs arr ->YeZ last bs arr.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time R0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
pose proof(proj2 Inv)as(h2&parts&records&zones&old&fresh&index&H2&_&OldRows&_&_&Strong&_).
assert(Eh:h2=hp)by(unfold Yn in H2,Hp;rewrite Hp in H2;injection H2 as ->;reflexivity).
subst h2.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(SegLo:forall m,List.In m((os++fs)++ws) ->forall c kl,YV m c kl ->w2n bs+80<=w2n c/\w2n c+kl<=w2n hp).
{ intros m Im c kl Seg.
destruct(proj1 Gr m Im)as((V&Wd&Wide&Live) &Apart).
destruct(YcF en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
lia. }
assert(BlockT:List.Forall2(YaU last bs)(block_rows++[YaJ])os).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|]|exact Br].
- intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ Ir)|reflexivity].
- intros x Cx;apply Old;unfold YA in Cx;unfold lo in*;lia. }
intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(Yevw last last bs _ items os(fun _ _=>eq_refl)BindT BlockT q Inq)as(m&Im&Am).
assert(ImAll:List.In m((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Im).
assert(Rm:Ybj last hp m).
{ destruct(proj1 Gr m ImAll)as((LowQ&WidthQ&WideQ&ContentQ) &_).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(Yl6 en last hp hp(Yq m)(Yav m)(table_stride m)(table_lanes m)(table_arrays_at m)ContentQ(N.le_refl _)WidthQ eq_refl Dom Byte).
intros b0 n0 cellQ SegQ CellQ;destruct(SegLo m ImAll b0 n0 SegQ)as(SLo&SHi).
unfold YA in CellQ;apply Old;unfold lo in*;lia. }
assert(Eqm:q=m).
{ apply(Ya8 last hp' hp q m(YaQ last hp' q(ReadyT q Inq))Rm);exact(eq_sym Am). }
subst q.
destruct(Yevw en en bs _ os old(fun _ _=>eq_refl)Br OldRows m Im)as(i&Ii&Ai).
assert(Emi:m=i).
{ apply(Ya8 en hp hp m i(proj1(proj1 Gr m ImAll))(YaQ en hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp old OldRows(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c kl Seg).
Qed.
End QbpU.
Module QbpV.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar QbC Qa0 Qde QaT Qbk QZ QQ QG QJ Qaf QY Qab Qac QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D Q4N QI0 Qab QaT QU Qb7p QjH QcQ.
Import SourceSemantics Parameters.
Import Qb7q QUN Qb7 QcR Qan Qah Qb7s Qb7p Q4N QjH Qb7u.
Import QaW Qai.
Import QT QJ Qaf QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QY QaX QG.
Import SourceSemantics.
Import Qah Qe2 Qbk QeE QG Qc5 Qdp Qac QgU Qan QbX Qb7 Qab Qau Qfq QeV Qa0 Qa7 Qar Qez Qde Qg5 Qhu QcR QcQ Qju Qfi Qat QbS QaT QU QZ Qca QbLC QbpR QbpT QbpU Quu Qay QcD QgY QaC QbC.
  Theorem Yh1T input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall x:word 64,lo<=w2n x ->w2n x+8<=w2n bo ->memory last x=memory en x.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time x Lo Hx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(OwnBo:owns bo 72)by(left;left;left;unfold Ybz,journal_output_regions,YLV;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_&_&BoHp).
apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia)Nib);unfold lo in*;try assumption;lia.
Qed.
  Theorem Yh1U input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YeZ s bs arr ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->YeZ t bs arr/\forall x:word 64,YA(YD bs)(w2n bo-w2n(YD bs))x ->lo<=w2n x ->memory t x=memory s x.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut R0 K88 KBo BoArr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yqj block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YqI s t bs _ Eq R0)|intros x _ _;exact(f_equal(fun z=>memory z x)Eq)].
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YrX s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:Yiz en aw addr)by(change(Yiz(Yl en)aw addr);rewrite Entry;exact Row).
pose proof(YqI s en bs _ Entry R0)as Ren.
assert(KeyArr:w2n(YD bs)<=w2n arr+128)by lia.
destruct(Yh1R en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Ren KeyArr Exec)as(Tf&_&RowsF).
pose proof(Yevr en bs bo arr ltac:(lia)BoArr Ren)as Env.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out before _ D Root To),<-(Yks input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(YrX fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(YqI fin before bs _ Next RowsF)as Rb.
pose proof(Yh1S input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)Rb)as RowsL.
split;[exact(YqI last t bs _ Exit RowsL)|].
intros x XGap Lo.
assert(XBo:w2n x+8<=w2n bo)by(unfold YA in XGap;lia).
change(memory(Yl t)x=memory s x);rewrite Exit;change(memory last x=memory s x).
rewrite(Yh1T input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)x Lo XBo).
change(memory(Yl before)x=memory s x);rewrite Next;change(memory fin x=memory s x).
rewrite(Yh1O en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv x Me Te In Exec Env K88 KBo XGap).
change(memory(Yl en)x=memory s x);now rewrite Entry.
Qed.
End QbpV.
Module QbpW.
Import Qat Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qbk QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QgU Qag QbX Qab Qbh Qau Qfq QeV Qa0 Qa7 Qar.
Import alignment.
Import QcJ QbC QbA Qde.
Import alignment.
Import Qcy Qmv Qju Qfi QaC QaL Qat QbS Qwj Qbi QbA Qauc Qzv QG Qaa Qab Qac QgI Qag.
Local Abbreviation allocation:=(YhT false).
Import QatK Qdr Qks Qwj Qju Qauc Qb7g Q5K QlK Qeh Qoq QDN QeJ.
Import Qb7h Qcy Quu.
  Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU t bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaC s hp r) ->(forall r,List.In r old ->YaC t top r) ->YeZ s bs arr ->YeZ t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(Yvp t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.
  Theorem Yh1V {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Tables s ->YbG s msg ->YeZ s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t/\YeZ t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(Yexu initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final&MsgWords&WarmWords).
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=YeE s hp dir parts records zones).
set(pinned:=fun b k=>YNZ bs tx(old++fresh)b k \/pieces b k \/(b=packet/\k=bytes)).
assert(PacketRange:88<=w2n packet/\24<=bytes/\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,Yu5 pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(r&I&S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcF s hp _ _ _ _ Live L Wide b k S).
- exact(YnP s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:Yau(Yu5 pinned buf)index).
{ intros b k q m[[A|[P|(-> & ->)]]|S]Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov&Rows&Lists).
exact(YCL s hp dir parts records zones q m(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(YeBC initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(more:=YwV parts hp top).
assert(Shape:more=parts \/(more=Yqg parts hp top/\w2n hp+24<=w2n top))by(unfold more,YwV;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> &_)];[exact P|left;exact P]).
assert(Ret:forall b k,YcI parts records zones b k ->YcI more records zones b k).
{ intros b k((p&n0&P&L&U) &Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(Dt:YcV t top dir more records zones).
{ refine(Yp0 s t hp top dir parts more records zones Dir(path_mapped _ _ _ _ M Root)Dom Byte Ptr(proj1 Span)Shape(Yap _ _(proj1 fill_preserves_account_directory)(allocation,s)C(proj2 fill_preserves_account_directory)_ _ Run)_).
intros b k P a Cell;apply(Words b k a(or_intror(or_introl P))Cell).
destruct Regions as(_&_&_& (Cov&Rows&Lists) &_).
pose proof(YCL s hp dir parts records zones buf 64(proj2(proj2(proj2(proj2(proj2 Dir)))))Cov Rows Lists b k P).
unfold YU in*;unfold YA in Cell;lia. }
assert(OwnBuf:YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YV r b k ->YA b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg)))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YA in Cell;[right|left];lia. }
assert(Fb:forall a,YA bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(or_introl(conj eq_refl eq_refl))));unfold YA in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,YA tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a(or_introl(or_intror(or_introl(conj eq_refl eq_refl))))Cell);unfold YA in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->Ybj s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))).
assert(HeatT:YBO t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+destruct(WarmReady r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yl6 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+intros b k Seg;apply Ret;exact(YeYe s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaC t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(YdN index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k(or_introl(or_intror(or_intror(conj eq_refl eq_refl))))Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- exact(Yls s t hp top _ _ G(proj1 Span)Dom Byte(fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:YaC s hp r).
{ apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Ft;unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)C(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m(or_introl(or_introl O))Seg).
- intros b k q m O Seg;exact(Kept b k q m(or_intror O)Seg).
- exact(Y0P s t hp top dir parts records zones index(YdN index arrays)Dir Safe New eq_refl Origin).
- destruct Regions as(B&T&X&S&K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End QbpW.
Module QbpX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qbk Qbp7 QYd Qat QeJ QZ QT QU QbS QcJ QI0 QQ QbC Qk3 Qar QaT Qa0.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yh1W {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop)(fence0:word 64)(len0:N):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YdW s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) ->List.In br(block_rows++[YaJ]) ->Yj s bs(record_offset br)=Word dst ->YemG s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YdW t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) /\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tx&G&Strong&Sep&Name&Width&Start&Live&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Slab) &Last)Bin D Q Tk K V Run.
destruct(Yh0X s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns(fun p k=>p=fence0/\k=len0)(fun _=>True)Cover M ltac:(split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);split;[split;[exact Heat|split;[intros p k(-> & ->);exact Slab|intros;exact I]]|exact Last])Bin D Q Tk K V Run)as((Final&h&ps&rs&zs&os&fs&ix&P&Cat&B&T&Gr&St&Sp&N&W&Lo&R&Ap&Sc&Sa&Fl&Bd&Reg& (Heat0&Shield&_) &End) &Keep).
- split;[split;[exact Final|exists h,ps,rs,zs,os,fs,ix]|exact Keep].
do 17(split;[assumption|]).
exact(conj(conj Heat0(Shield fence0 len0(conj eq_refl eq_refl)))End).
Qed.
Theorem Yh1X {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret(fence0:word 64)(len0:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->YdW s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yiz s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YdW t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0).
Proof.
intros owns M Init Bin Tin Sz D S Row Tk K V Run.
refine(proj1(Yh1W s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns fence0 len0(fun _ _ H=>H)M Init Bin D _ Tk K V Run)).
right;exists tr,src;auto.
Qed.
End QbpX.
Module QbpY.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaQ QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qfi Qb4D.
Import Qlr QYd QdZ.
  Theorem Yh1Y {F}(b s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(sources:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let ext:=fun(b0:word 64)(n0:N)=>owns b0 n0 \/sources b0 n0 in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->YZ s bs tx msg fence first ext ->Ycd(sources)b s ->List.In br(block_rows++[YaJ]) ->Yj s bs(record_offset br)=Word dst ->YemG s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YZ t bs tx msg fence first ext/\Ycd(sources)b t.
Proof.
intros owns ext M Init Ext Kb Bin D Q Tk K V Run.
assert(Q2:YemG s tx br ext key).
{ destruct Q as[(Fit&Cov)|R];[left;split;[exact Fit|intros a W;destruct(Cov a W)as(b0&n0&O&C);exists b0,n0;exact(conj(or_introl O)C)]|right;exact R]. }
destruct(Yeor true s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret ext(fun b0 n0 H=>or_introl H)M(conj Ext(proj2 Init))Bin D Q2 Tk K V Run)as((Rt&_) &Keep).
split;[exact Rt|].
intros b0 n0 a S C;rewrite(Keep b0 n0 a(or_intror S)C);exact(Kb b0 n0 a S C).
Qed.
End QbpY.
Module QbpZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaX QaI Qat Qbs Qab QJ.
Open Scope N_scope.
Import Qbi QlA QaL Qau Qwj Qk3 QeJ.
  Lemma Yh1Z {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fence0:word 64)(len0:N):Yl t=Yl s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0).
Proof.
intros Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX)].
assert(Move:forall h reg rs,Ydc s h reg rs ->Ydc t h reg rs).
{ intros h reg rs G;eapply Yls;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YBO _ _ _ _ _ _) /\ _=>split;[|exact SlabE]end.
all:try match goal with|- _/\ YBO _ _ _ _ _ _=>split;[exact Packet|eapply YeYf;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(YuO s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End QbpZ.
Module Qbpa.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaQ QaC QbS QIN QkZ QeJ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4D Qqa QI0 Qab QaT QU.
Import Qb7p QbpS Qay QaC.
  Import QbpT QbpX QbpY QbpZ QKm Qk3 QeJ Qlr QYd.
  Theorem Yh1a {F}(s t b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let ext:=fun(b1:word 64)(k:N)=>owns b1 k \/sources b1 k in mapped s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) ->YZ s bs tx msg fence first ext ->Ycd(sources)b0 s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) /\ YZ t bs tx msg fence first ext/\Ycd(sources)b0 t.
Proof.
intros owns ext M SlabS ExtS Kb Addr Aw Indexed Run.
pose proof(Yd6 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabS)as Inv.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YpK s t bs(Yq q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaJ)=Word(Yq q))by(change(Yj(Yl en)bs 72=Word(Yq q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:Yiz en aw addr)by(change(Yiz(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(Yh1Z s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry SlabS)as SlabEn.
pose proof(Yd6 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(YvA s en bs tx msg fence first ext Entry ExtS)as ExtEn.
assert(KbEn:Ycd(sources)b0 en).
{ intros b1 k a Sg C;change(memory(Yl en)a=memory b0 a);rewrite Entry;exact(Kb b1 k a Sg C). }
pose proof(Yh1X en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaJ spec _ aw addr(n2w 1)rv fence0 len0 Me SlabEn Member InSpec eq_refl D S I T K V Body)as SlabFin.
destruct(Yh1Y b0 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaJ _ addr(n2w 1)rv sources Me Ie ExtEn KbEn Member D ltac:(right;exists spec,aw;split;[exact InSpec|split;[reflexivity|split;[exact S|exact I]]])T K V Body)as(ExtFin&KbFin).
split;[exact(Yh1Z fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit SlabFin)|split].
- exact(YvA fin t bs tx msg fence first ext Exit ExtFin).
- intros b1 k a Sg C;change(memory(Yl t)a=memory b0 a);rewrite Exit;exact(KbFin b1 k a Sg C).
Qed.
End Qbpa.
Module Qbpb.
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
Import Qau QbM Qa0 QeJ Qar Qfq Qae QaT Qa7 QQ QT QJ QZ QaP QbW Qks Qeh Qbi QaQ Qiq Qdr Qbk QbA Qde Qeo Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qiq QQ Qab QJ Qar Qae Qad.
Open Scope N_scope.
Import Qbi Qbk QbA Qde Qa0 Qa7 QaQ QpU QkZ QBq Qwj QVq Qoq QcF Qj2.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:= (YZ s bs tx msg fence first owns/\ YVA s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h parts records zones=>if warm then YcI parts records zones packet bytes/\YBO s h parts records zones msg else YcI parts records zones packet bytes)).
Import Qb3k Qk3 QeJ.
  Theorem Yh1b {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop)(fence0:word 64)(len0:N):owns(n2w 88)(w2n bs+80-88) ->mapped s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0).
Proof.
intros OldPrefix M(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Extra&IX)H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YAc s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Away).
destruct(YcF s hp _ _ _ _ Live Base Wide b k Seg)as(Low&Len&Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcV t top dir parts records zones).
{ eapply(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a[L U];pose proof(Yvq s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b k Piece).
destruct(YnP s hp dir parts records zones Dir b k Piece)as(_&_&End);apply Keep;lia. }
assert(Move:forall r,YaC s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->YaC t top r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:YaC t top index).
{ apply(Move index Ready);intros b k a S[L U];pose proof(Ydn s hp index b k Ready S).
destruct Ready as(Base&W&Wide&Live);pose proof(YhH s hp _ _ _ _ Live Base Wide b k S)as(_&_&End);apply Keep;lia. }
assert(ExtraT:(YcI parts records zones packet bytes/\YBO t top parts records zones msg) /\ YcI parts records zones fence0 len0).
{ destruct Extra as((Packet&Heat) &SlabE);split;[split;[exact Packet|]|exact SlabE].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeYe s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yl6 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply Yls;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.
Qed.
End Qbpb.
Module Qbpc.
Import Qat Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qac QgU Qan Qcr Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import QgF Qaq Qci Qd6 Qcr Qg5 Qhu QcR QcQ.
Import alignment.
Import QbW Qat Qb3p.
Example witness_registration_names:forallb(fun key=>forallb(Qag.entry_ok key Yrs)(functions guestAst) &&keeps_key key Yrs after_block_read&&keeps_key key Yrs(Yh guestFn_ws_storage_root_of)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb3q Qbpb Qk3 QeJ.
  Theorem Yh1c body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop)(fence0:word 64)(len0:N): (body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YdW en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0) ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YdW last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcI parts records zones fence0 len0).
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YEA en last x rv C);[|exact Run].
apply(YEQ input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(YhV body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgD en).
{ exists hp;split;[exact Hp|unfold Yuj;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yh1b en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns fence0 len0 Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yrs body=true)by(destruct Kind as[->| ->];assumption).
exact(Yap _ _ G(body,en)C K _ _ Run).
Qed.
End Qbpc.
