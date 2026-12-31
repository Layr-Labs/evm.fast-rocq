From Candidate Require Import ProofBatch0125 ProofBatch0022 ProofBatch0021 ProofBatch0009 ProofBatch0003 ProofBatch0006 ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0002 ProofBatch0004 ProofBatch0001 ProofBatch0007 ProofBatch0010 ProofBatch0023 ProofBatch0026 ProofBatch0025 ProofBatch0012 ProofBatch0013 ProofBatch0035 ProofBatch0036 ProofBatch0024 ProofBatch0028 ProofBatch0046 ProofBatch0056 ProofBatch0054 ProofBatch0040 ProofBatch0038 ProofBatch0044 ProofBatch0039 ProofBatch0034 ProofBatch0091 ProofBatch0081 ProofBatch0066 ProofBatch0116 ProofBatch0057 ProofBatch0078 ProofBatch0045 ProofBatch0063 ProofBatch0047 ProofBatch0041 ProofBatch0084 ProofBatch0065 ProofBatch0090 ProofBatch0082 ProofBatch0076 ProofBatch0085 ProofBatch0089 ProofBatch0095 ProofBatch0011 ProofBatch0059 ProofBatch0073 ProofBatch0064 ProofBatch0058 ProofBatch0080 ProofBatch0055 ProofBatch0062 ProofBatch0072 ProofBatch0119 ProofBatch0077 ProofBatch0067 ProofBatch0061 ProofBatch0074 ProofBatch0113 ProofBatch0120 ProofBatch0086 ProofBatch0094 ProofBatch0070 ProofBatch0104 ProofBatch0093 ProofBatch0103 ProofBatch0019 ProofBatch0088 ProofBatch0069 ProofBatch0052 ProofBatch0051 ProofBatch0112 ProofBatch0111 ProofBatch0068 ProofBatch0079 ProofBatch0115 ProofBatch0043 ProofBatch0053 ProofBatch0020 ProofBatch0071 ProofBatch0060 ProofBatch0083 ProofBatch0092 ProofBatch0100 ProofBatch0101 ProofBatch0102 ProofBatch0098 ProofBatch0049 ProofBatch0097 ProofBatch0099 ProofBatch0096 ProofBatch0121 ProofBatch0124 ProofBatch0123 ProofBatch0122 ProofBatch0075 ProofBatch0087 ProofBatch0118 ProofBatch0005 ProofBatch0105 ProofBatch0037 ProofBatch0032 ProofBatch0114.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Stdlib Require ZArith.
Module QcTF.
Import QcTD QcSu QcTE.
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
Import QfQ QyQ.
Open Scope N_scope.
Import Qam QZ QN QT.
Import FrameIterationWork Qer QfQ.
Import Qc1 Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaj Qab QbK.
Local Opaque evaluate.
Import QaI Qcf Qaf QG.
Import SourceSemantics.
Import Qah QbK Qjh QhK Qc1 Qac Qcc QQP QVP Qdj QaM QaH.
Import Parameters.
Import QY Q4e Qx5 QacW QaEk QxX Qai Qaw Qas QaEp Qk6 Qfp Qao Qfg.
Theorem YiPU input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->setter_tables_from start(lower+1) ->Y1a start lower ->lower<=clock x ->reached QG.entry_call start Yce x ->exists ev rec,YqA x ev rec/\w2n rec+104<=w2n ev/\Yd4 ev/\ YH ev/\scratchStart<=w2n rec.
Proof.
intros D start Prior Saved Setters Rows Low At;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
destruct(YiPT start x C At)as(s&z&Clock&Site&Store&Same&w&V).
destruct(Ybdc start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(Ybda start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcST start proc msg lower Map(YLI start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(YcRZ start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:Y7 frame)by(unfold Y7,YaH in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
destruct(Yd7P frame done_ parent(n2w 0)msg ret(path_mapped _ _ _ _ Map Enter)A Extent Parent Cur Kind Msg Run)as(ev&rec&Returned&Active&Record&Gap&Cells&Value&Floor&Away).
assert(FA:YbQJ frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQK frame done_ ret(YJ _ _ C _ _ Enter)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
destruct(YaXc frame done_ parent(n2w 0)msg ret Parent Cur Kind Msg Run)as(c&r&prev&_&Ec&Rc&_&_&Tag&_).
rewrite Active in Ec;injection Ec as<-;rewrite Record in Rc;injection Rc as<-.
assert(Pub:YqA u ev rec)by(exact(YbPj done_ u ev rec OutData(conj Active(conj Record Tag)))).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ Map Path).
assert(Foot:forall en,reached preparation u Ya0 en ->Yx en=Yx u ->YbQe en ev rec/\Ybpb en ev rec).
{ intros en Edge Eq;pose proof(YbPj u en ev rec Eq Pub)as Root;split.
- apply(YboZ en ev rec msg(path_mapped _ _ _ _ Mu Edge)Root Cells);[|exact Away].
unfold Yj;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value.
- assert(AtOpen:Y7 done_)by exact(YHW frame done_ _(path_mapped _ _ _ _ Map Enter)A Run Logic.I).
assert(Entry:Y7 en).
{ unfold Y7,YaH in*;rewrite(f_equal snd Eq:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact AtOpen. }
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
apply(YiPO input ctxt s0 k en lower D Setters ltac:(pose proof(YiOa _ _ _ _ _ _ Prep Edge);lia) (Rows u en Pu Tu Edge Eq ltac:(rewrite Prep;cbn[snd];lia))ev rec msg);try assumption.
2:{ unfold Yj;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Edge]. }
pose proof(YbPj s z ev rec Same(Ybpd u s ev rec Mu Pub Gap Cells Foot Prep))as(E&R&K).
destruct(YbS z x _ _ _ _(YdJ z _ rec 24 R) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
destruct(Ybl _ _ _ _ Store)as(_&G);exists ev,rec;split;[|exact(conj Gap(conj Cells(conj Layout Floor)))];unfold YqA;rewrite G;split;[exact E|split;[exact R|]].
unfold Yj;rewrite Keep;[exact K|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End QcTF.
Module QcTG.
Import QcTD QcSu QcTE.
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
Import QfQ QyQ.
Open Scope N_scope.
Import Qea Qam QZ QN QT.
Import FrameIterationWork Qer QfQ.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QbK.
Local Opaque evaluate.
Import QaI Qcf QG.
Import SourceSemantics.
Import Qah Qcl QbK QhK Qac Qdj QaM QaH.
Import Parameters.
Import QY Q4e Qx5 QacW QxX Qai Qaw Qas Qk6 Qfp Qpj QcP QhC QNp Qjd Qjt Qaqt Qaqu QZ Qao Qea Qi7 Qfg.
Theorem YiPV input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->setter_tables_from start(lower+1) ->Y1a start lower ->lower<=clock x ->reached QG.entry_call start Yce x ->exists ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Yhu x ev(rec+n2w 103)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
destruct(YiPT start x C At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(Ybdc start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(Ybda start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcST start proc msg lower Map(YLI start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(YcRZ start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:Y7 frame)by(unfold Y7,YaH in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Yd7P frame done_ parent(n2w 0)msg ret Mf A Extent Parent Cur Kind Msg Run)as(ev&rec&Returned&Active&Current&Gap&Cells&Value&Floor&Away).
assert(FA:YbQJ frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQK frame done_ ret(proj1 Mf)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
destruct(YcNL frame done_ parent(n2w 0)msg ret Mf Parent Cur Kind Msg Run)as(other&linked&Other&_&Linked&_&_&Logs&AddressOrder).
rewrite Returned in Other;injection Other as<-;rewrite Current in Linked;injection Linked as<-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YwE;lia).
assert(Above:scratchStart<=w2n a)by lia.
pose proof(YHW frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(Ybph frame done_ ret(proj1 Mf)Run)as(_&cursor&Key&Order).
rewrite Current in Key;injection Key as<-.
assert(OpenedOrder:Yek(w2n a)(globals done_)).
{ destruct Order as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(StartLogs:Yhu done_ ev a).
{ apply(Ydxg done_ ev a Logs);intros l data L Data;pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:Yhu u ev a).
{ apply(Yuq done_ u ev a Layout StartLogs);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
assert(PrepLogs:Yhu s ev a).
{ refine(Ydxk u s ev a(proj1 Mu)Layout FromOpen _ Prep).
intros en result value Depth In Call.
assert(Dp:reached QG.entry_call start Ya0 en).
{ eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Depth]. }
assert(Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd In:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact Active. }
assert(Message:Yj en ev 112=panSem.Word msg).
{ unfold Yj;rewrite(f_equal fst In:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
assert(EnLogs:Yhu en ev a).
{ apply(Yuq u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
assert(EnArena:Y7 en)by(unfold Y7,YaH in*;rewrite G;exact DoneArena).
assert(EnOrder:Yek(w2n a)(globals en))by(rewrite G;exact OpenedOrder).
intros cell Later Region.
pose proof(path_mapped _ _ _ _ Map Dp)as Men.
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
refine(Ydxn en result ev msg value cell Men Ev Message Cells Extent _ _(YiPP input ctxt s0 k en lower D Setters ltac:(pose proof(YiOa _ _ _ _ _ _ Prep Depth);lia) (Rows u en Pu Tu Depth In ltac:(rewrite Prep;cbn[snd];lia))ev msg a Dp Ev Message Extent Layout Cells Above EnLogs EnArena EnOrder cell Later Region)Call).
- lia.
- destruct Region as[Below| ->];[lia|rewrite YwE by lia;lia].
}
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qi7.Ydxo u s(strlit "cur_cont")(proj1 Mu) (proj2 active_writer_table)(proj2 ProofBatch0066.Qi7.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qi7.Ydxo u s(strlit "ev")(proj1 Mu) (proj1 active_writer_table)(proj1 ProofBatch0066.Qi7.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Active. }
destruct(YbS z x(YfK(strlit "cur_cont")24)(Var Local(strlit "snapshot")) (rec+n2w 24)%w w(YdJ z _ rec 24 Curz)Snapshot Store)as(_&_&Keep).
destruct(Ybl _ _ _ _ Store)as(_&Globals).
exists ev,rec;rewrite Globals;split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|]]]]].
assert(After:Yhu x ev a).
{ apply(Yuq s x ev a Layout PrepLogs);intros addr Later.
rewrite Keep.
- exact(f_equal(fun m=>m addr)(f_equal fst Same)).
- intro Eq;apply(f_equal w2n)in Eq;rewrite YwE in Eq by lia;lia. }
exact After.
Qed.
Theorem YiPW input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->setter_tables_from start(lower+1) ->Y1a start lower ->lower<=clock x ->reached QG.entry_call start Yce x ->exists ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ Yhu x ev(rec+n2w 16)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
destruct(YiPV input ctxt s0 k x lower D Prior Saved Setters Rows Low At)as(ev&rec&E&C&Fr&Floor&Gap&l&data&Older&Rest).
exists ev,rec;split;[exact E|split;[exact C|exists l,data;split;[|exact Rest]]].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room.
rewrite YwE in Older by(change(dimword 64)with 18446744073709551616;lia).
rewrite YwE by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcTG.
Module QcTH.
Import QcSs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QuA Qaj Qdj Qqz Qdu QWs Qcc Qao QZ Qcl Qag QJ Qaq Qaf Qac QQ Qbz QG QN QT Qco Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import QaG Qbn Qah QY QaJ Qai QbO.
Import QaI Qhk Q1X QkA Ql0 QbAs Q0l QakV Qfx Qfg Q1n Qkk QuA QOl Qxe Qcc QSk QJ Qaq Qqz Qaa Qaw Qacy Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q1p Qfx Q0l Q1X QZE QcK Qfg Qao QG QQ QT QN QJ Qaa Qaw Qah QZ QY Qab Qqz Qhk QOl QFK Qxe Qaq Ql0 Qai QaI Qdj Qco Qaj Qaf QuA QRt QRI Qag Qcl.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfx Q0l Q1X QZE Qfg Qao QG QQ QT QN QJ Qaw Qah QZ QY Qab Qqz Qhk QOl QFK Qxe Qaq Ql0 Qai QaI Qdj Qco Qaj Qaf QuA QRt QRI Qag Qcl Qac Qaa QcK QbQR Q1p.
Open Scope N_scope.
Import QmI QbQR Qa9u Qbq QSk QaG QBb QCX Qfx Qao QN2 Qkk QbL Qcc.
Example opening_arena_check:arena_check(YqS YbQo(strlit "frame_new"))YfJ=true.
Proof. vm_compute;reflexivity. Qed.
Import QmI Qm7 QcSt.
Definition YiPX {F}(field:word 64->word 64->Prop)(start:state 64 F)lower:=forall prep en ev rec msg,reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->reached preparation prep Ya0 en ->Yx en=Yx prep -> (exists rv fin,evaluate(Ya0,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart -> (forall a,a=(ev+n2w 112)%w \/field ev a ->Yf9a en msg a).
Definition YiPY {F}:=@YiPX F YetJ.
Definition YiPZ {F}:=@YiPX F Yf9P.
Theorem YiPa input ctxt s0 k lower(field:word 64->word 64->Prop): (forall ev a,field ev a ->Yf9Q ev a) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiPX field start lower ->forall s en fin ev rec v,reached QG.entry_call start preparation s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation s Ya0 en ->Yx en=Yx s ->evaluate(Ya0,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->forall a,field ev a ->memory fin a=memory en a.
Proof.
intros Class D start U P Setters Sites prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(Yay _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yd7O input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YE en ev)by(unfold YE in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:Yd4 ev)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycm en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Cut)))V Ext)as Auth.
assert(Init:Qacy.word_locals start).
{ change(Qacy.word_locals s0);eapply Yf9U;[exact D|apply Yd8z]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(Yf9R _ _(Class ev a Field))as(i&Fits& ->);rewrite Yo by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(Yf9R _ _(Class ev a Field))as(i&Fits& ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !Yo in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached Ya0 en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->Yfs b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(Yf9b input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yo by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(Yf9T en fin ev msg v a Me A V Cells Fr Ext(Class ev a Field));[| |exact Run].
- intros p x At;exact(proj1(Yd96 QG.entry_call start p x(proj1 M)eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YEk in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+exact(YhB body(set_locals ls(dec_clock x))a(YJ _ _ C _ _ At) (Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _(YJ _ _ C _ _ At)Enter)r z Body).
+pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaL,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached Ya0 en YaL entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yj x ev 112=panSem.Word msg).
{ apply(Ybof en x ev msg site args C V);try assumption.
apply(Yboh en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(YddN start prep en entry lower ev rec a M(Yab _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(YiOY _ _ _ _ _ _ _ _ Run R Body);lia).
exact(Yf9W input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away(YbqQ entry a _(path_mapped _ _ _ _ Me R)Ord) (Yd5T input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
Theorem YiPb input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiPY start lower ->Yf9O start lower.
Proof. exact(YiPa input ctxt s0 k lower YetJ(fun ev a H=>or_introl H)). Qed.
Definition YiPc {F}(start:state 64 F)lower:=forall prep en ev rec msg,reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->reached preparation prep Ya0 en ->Yx en=Yx prep -> (exists rv fin,evaluate(Ya0,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->forall a,a=(ev+n2w 112)%w \/Yf9Q ev a ->Yg1s en msg a.
Theorem YiPd input ctxt s0 k lower field: (forall ev a,field ev a ->Yf9Q ev a) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiPc start lower ->YiPX field start lower.
Proof.
intros Class D start Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Choice.
assert(Field:addr=(ev+n2w 112)%w \/Yf9Q ev addr)by(destruct Choice;[now left|right;now apply Class]).
pose proof(Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field)as Raw.
intros te count T Cnt Pos entry InDeleg site s f args b ls rt Site Call Sel Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Hit InDeleg)as At.
destruct Layout as((Lo&Hi&Al) &Ev&_).
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|].
destruct(Yf9R _ _ F)as(i&I&E);exists i;split;[now right|exact E]. }
destruct Off as(i&Off&Eq).
change(w2n ev+280<=2965299200)in Hi.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:scratchStart<=w2n addr)by(rewrite Eq,Yo by(cbn in Off;intuition lia);lia).
apply(YfVC Ycy entry b(set_locals ls(dec_clock s))addr(YbI _ _ _ _ _ _ _ _ _ Site Call Enter)).
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(YJ _ _(proj1 M)_ _ Hit)depth_keeps_active InDeleg))as G.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals en=globals prep)).
refine(YfVB input ctxt s0 k entry ev addr D At(eq_trans G Active)High _ _).
- intros j J Bad;rewrite Eq in Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(cbn in Off,J;intuition lia).
cbn in Off,J;intuition lia.
- intros q u g xs body loc sh Visit Here SelG Diff E;destruct(YbpF g SelG)as[->|[->|Other]].
+exact(YbpB start u q xs body loc sh addr M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit)Here E High).
+exact(YbpD input ctxt s0 k entry q u xs body loc sh addr D At Visit Here E High).
+exact(Raw te count T Cnt Pos entry InDeleg q u g xs body loc sh Visit Here Other Diff E).
Qed.
Theorem YiPe input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YiOS start lower ->YiPc start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Diff Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YE en ev)by(unfold YE;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_&Hi&_);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:Yd4 ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite<-(proj2 Me);exact(YfzB en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|];destruct(Yf9R _ _ F)as(i&I&E);exists i;split;[now right|exact E]. }
destruct Off as(i&Off& ->).
apply(YfVC Ycy entry b _ _(YbI _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YiOR input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg(preparation_depth_arenas start prep en lower M(Yab _ _ _ D)U P Root Time Same)Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yo by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(Yg2q start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yo by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcTH.
Module QcTI.
Import QcSt QcSs QcTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc Qxe QbQR Qaw QcK Qaa QaG Qah QQ Qac Qai QN2 Qm7 QY QN Q1p QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiPf input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YiOS start lower ->YiPX(fun ev a=>a=(ev+n2w 136)%w)start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YE en ev)by(unfold YE;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_&Hi&_);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:Yd4 ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite<-(proj2 Me);exact(YfzB en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;136] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|Eq];[exists 112|exists 136];split;cbn;auto. }
destruct Off as(i&Off& ->).
apply(YfVC Ycy entry b _ _(YbI _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YiOR input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg(preparation_depth_arenas start prep en lower M(Yab _ _ _ D)U P Root Time Same)Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yo by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(Yg2q start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yo by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcTI.
Module QcTJ.
Import QcSs QcTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QuA Qaj Qdj Qqz Qdu QWs Qcc Qao QZ Qcl Qag QJ Qaq Qaf Qac QQ Qbz QG QN QT Qco Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import Qaqu QaG Qbn Qah QY Qai QbO.
Import QaI Qhk QbAs Q0l QakV Qfx Qfg Q1n Qkk QuA QOl Qxe Qcc QSk QJ Qaq Qqz Qaa Qaw Qacy Qaj.
  Theorem YiPg input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiPX(fun ev a=>a=(ev+n2w 136)%w)start lower ->forall prep en ev rec,reached QG.entry_call start preparation prep ->lower<=clock prep ->YE prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation prep Ya0 en ->Yx en=Yx prep -> (exists rv fin,evaluate(Ya0,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->Ydxl en(ev+n2w 136)%w.
Proof.
intros D start U P Setters Sites prep en ev rec Site Time Ev Cur Fr Gap Inside Same Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Yd7O input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YE en ev)by(unfold YE in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:Yd4 ev)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycm en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same Exit V Ext)as Auth.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
set(a:=(ev+n2w 136)%w).
assert(Ha:w2n a=w2n ev+136)by(unfold a;rewrite Yo by lia;reflexivity).
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;rewrite Ha,Yo in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached Ya0 en p s ->YN p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->Yfs b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(Yf9b input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yo by lia|rewrite Ha];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YEk in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
- exact(YhB body(set_locals ls(dec_clock x))a(YJ _ _ C _ _ At) (Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _(YJ _ _ C _ _ At)Enter)r z Body).
- pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaL,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached Ya0 en YaL entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yj x ev 112=panSem.Word msg).
{ apply(Ybof en x ev msg site args C V);try assumption.
apply(Yboh en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(YddN start prep en entry lower ev rec a M(Yab _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(destruct Exit as(rv&fin&Run&Cut);pose proof(YiOY _ _ _ _ _ _ _ _ Run R Body);lia).
exact(Yf9W input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away(YbqQ entry a _(path_mapped _ _ _ _ Me R)Ord) (Yd5T input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
End QcTJ.
Module QcTK.
Import QcSt QcSs QcTH QcTJ QcTD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QX2 QZ QT Qcc QcP Qaqu Qea Qaw Qav Qcl Qjd Qaa QbL Qao Qjt QfI QaG Qah Qcg QbH QacW Q2m QbK QQ QbO QaI Q4e QxX Qdj QbE6 QNp Qpj QkA Qfa Qwk Qac Qai Qx5 QaA Qfm Qbn QSk QbBx QbBw Qfg QJ Qaj Qm1 Qk6 Qcf Ql0 QfQ Qfp QbFc QY QN QG Qap Qi7 Qas.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Local Example prepare_heap_checks:check_marks[]Ya0=true/\Yg2 Ya0=true/\ excludes_site YmN YmT Ya0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YiPh input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiPX(fun ev a=>a=(ev+n2w 136)%w)start lower ->YiOS start lower ->forall prep en fin ev rec cut v,reached QG.entry_call start preparation prep ->lower<=clock prep ->YE prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation prep Ya0 en ->Yx en=Yx prep ->scratchStart<=w2n cut ->w2n cut<w2n ev ->Yhu en ev cut ->Y7 en ->Yek(w2n cut)(globals en) ->YcC en ev rec -> (forall a,Yep en ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a/\w2n a<w2n ev)) ->evaluate(Ya0,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->YcC fin ev rec/\(forall a,Yep fin ev a ->Yep en ev a) /\ memory fin(ev+n2w 88)%w=memory en(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep en fin ev rec cut v Site Time Ev Cur Fr Gap Inside Same Low Below Fresh Arena Order Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Yd7O input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YE en ev)by(unfold YE in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:Yd4 ev)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycm en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(YiPg input ctxt s0 k lower D U P Setters Auth136 prep en ev rec Site Time Ev Cur Fr Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))as Out136.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(YI _ _ _ _ Run Me)as Mf.
assert(Keep:forall a,Yep en ev a ->memory fin a=memory en a).
{ intros a O.
assert(Cell:scratchStart<=w2n a/\w2n a<w2n ev+192/\Ydxl en a).
{ destruct(Where a O)as[->|[->|(Hi&Lo)]].
- rewrite Yo by lia;split;[lia|split;[lia|]].
apply(YiPP input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order);[rewrite Yo by lia;lia|right;reflexivity].
- rewrite Yo by lia;split;[lia|split;[lia|exact Out136]].
- split;[lia|split;[lia|]].
exact(YiPP input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order a Hi(or_introl Lo)). }
destruct Cell as(Sc&Bl&Calls).
exact(Ydxn en fin ev msg v a Me A V Cells Ext Sc Bl Calls Run). }
assert(O88:Yep en ev(ev+n2w 88)%w)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[intros a O;exact(Y8c en fin ev rec a Pk Keep O)|exact(Keep _ O88)]].
apply(Yoi en fin ev rec Pk(YA3 en fin Me Mf));[|exact Keep].
intros low L;destruct prepare_heap_checks as(Marks&Pure&No).
exact(YNG Ya0 en fin low _ C Marks Pure No L Run I).
Qed.
  Theorem YiPi input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiPX(fun ev a=>a=(ev+n2w 136)%w)start lower ->YiOS start lower ->forall prep s ev rec cut,reached QG.entry_call start preparation prep ->lower<=clock prep ->YE prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n cut ->w2n cut<w2n ev -> (forall en,reached preparation prep Ya0 en ->Yx en=Yx prep ->Yhu en ev cut/\Y7 en/\Yek(w2n cut)(globals en)) ->YcC prep ev rec -> (forall a,Yep prep ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a/\w2n a<w2n ev)) ->evaluate(preparation,prep)=(None,s) ->lower<=clock s ->YcC s ev rec/\(forall a,Yep s ev a ->Yep prep ev a) /\ memory s(ev+n2w 88)%w=memory prep(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep s ev rec cut Site Time Ev Cur Fr Gap Low Below Hyp Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
pose proof(YI _ _ _ _ Run Mp)as Ms.
destruct(QaA.YaD YF preparation prep)as(cost&Work).
destruct(YCs prep s cost(proj1 Mp)Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&Dom&Visit)].
- destruct(YfGH prep s ev rec Same Mp Ms Pk)as(A&B);split;[exact A|split;[exact B|exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Same))]].
- assert(Men:mapped en)by(split;[exact Ce|rewrite Dom;exact(proj2 Mp)]).
destruct(YfGH prep en ev rec In Mp Men Pk)as(Pen&Oen).
destruct(Hyp en Visit In)as(Fresh&Arena&Order).
destruct(YiPh input ctxt s0 k lower D U P Setters Auth136 Rows prep en z ev rec cut value Site Time Ev Cur Fr Gap Visit In Low Below Fresh Arena Order Pen(fun a A=>Where a(Oen a A))Call ltac:(pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Call);lia))as(Pz&Oz&Kz).
pose proof(YI _ _ _ _ Call Men)as Mz.
destruct(YfGH z s ev rec Out Mz Ms Pz)as(Ps&Os).
split;[exact Ps|split;[intros a A;exact(Oen a(Oz a(Os a A)))|]].
rewrite(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Out:memory s=memory z)),Kz;exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst In:memory en=memory prep)).
Qed.
  Theorem YiPj input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiPX(fun ev a=>a=(ev+n2w 136)%w)start lower ->YiOS start lower ->Yf9O start lower ->lower+1<=clock x ->reached QG.entry_call start Yce x ->exists ev rec l,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\YcC x ev rec/\ (forall a,Yep x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n ev)) /\ YDI x ev rec l/\Yj x ev 88=panSem.Word l.
Proof.
intros D start U P Setters Auth136 Rows OpF Low At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
destruct(Ybdb start x C At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(Ybdc start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(Ybda start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcST start proc msg(lower+1)Map(YLI start(lower+1)Map Base U P)ltac:(lia)Process Ptr)as Extent.
pose proof(YcRZ start opening root_open(lower+1)Map Base U P eq_refl Open ltac:(lia))as Arenas.
assert(A:Y7 frame)by(unfold Y7,YaH in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Prev.
pose proof(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "evm_empty")D Enter ltac:(cbn;auto))as EmptyFrame.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Yd7P frame done_ parent(n2w 0)msg ret Mf A Extent Parent Prev Kind Msg Run)as(ev&rec&Returned&Active&Current&Gap&Cells&Value&Floor&Away).
assert(FA:YbQJ frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQK frame done_ ret(proj1 Mf)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YwE;lia).
assert(Above:scratchStart<=w2n a)by lia.
assert(Below:w2n a<w2n ev)by lia.
pose proof(YHW frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(Ybph frame done_ ret(proj1 Mf)Run)as(_&cursor&Key&Order).
rewrite Current in Key;injection Key as<-.
assert(OpenedOrder:Yek(w2n a)(globals done_)).
{ destruct Order as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(YcNL frame done_ parent(n2w 0)msg ret Mf Parent Prev Kind Msg Run)as(other&linked&Other&_&Linked&_&_&Logs&AddressOrder).
rewrite Returned in Other;injection Other as<-;rewrite Current in Linked;injection Linked as<-.
assert(StartLogs:Yhu done_ ev a).
{ apply(Ydxg done_ ev a Logs);intros l data L Data;pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:Yhu u ev a).
{ apply(Yuq done_ u ev a Layout StartLogs);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
pose proof(YI _ _ _ _ Run Mf)as Md.
assert(EmptyDone:empty_word done_).
{ pose proof(YeQ input ctxt s0 k QG.entry_call _ u(strlit "evm_empty")D Path ltac:(cbn;auto))as(e&Ee).
exists e;rewrite<-(f_equal snd OutData:globals u=globals done_);exact Ee. }
destruct(Yf87 input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)as(child&rec' &Ret' &Cur' &_&Full).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
pose proof(Full ltac:(destruct Layout as(_&Roof&_);lia))as Pd.
destruct(YfQt input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)as(child&rec' &Ret' &Cur' &Where).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
destruct(Yf8T frame done_ parent(n2w 0)msg ret Mf EmptyFrame Parent Prev Kind Msg Run)as(child&rec' &l&Ret' &Cur' &L88&Pl).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
destruct(YfGH done_ u ev rec OutData Md Mu Pd)as(Pu&Ou).
assert(Gu:globals u=globals done_)by exact(f_equal snd OutData).
assert(SiteU:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(ActU:YE u ev)by(unfold YE;rewrite Gu;exact Active).
assert(CurU:FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gu;exact Current).
assert(Hyp:forall en,reached preparation u Ya0 en ->Yx en=Yx u ->Yhu en ev a/\Y7 en/\Yek(w2n a)(globals en)).
{ intros en Depth In.
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
split;[|split;[unfold Y7,YaH in*;rewrite G;exact DoneArena|rewrite G;exact OpenedOrder]].
apply(Yuq u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(WhereU:forall c,Yep u ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n a<w2n c/\w2n c<w2n ev)).
{ intros c O;destruct(Where c(Ou c O))as[E|[E|(Lo&Hi)]];[left;exact E|right;left;exact E|right;right;lia]. }
destruct(YiPi input ctxt s0 k lower D U P Setters Auth136 Rows u s ev rec a SiteU ltac:(lia)ActU CurU Layout Gap Above Below Hyp Pu WhereU Prep ltac:(lia))as(Ps&Os&K88s).
assert(Ops:forall j,(j=8 \/j=232) ->memory s(ev+n2w j)%w=memory u(ev+n2w j)%w).
{ intros j J.
assert(Af:YetJ ev(ev+n2w j)%w)by(exists j;split;[destruct J as[-> | ->];cbn;tauto|reflexivity]).
destruct(YaD YF preparation u)as(jj&W).
destruct(YCs u s jj(proj1 Mu)Prep W)as[(Eq&_)|(en&fin&v&cost&C' &SameE&Body&Grade&End&_&_&Inside)].
- now rewrite(f_equal fst Eq:memory s=memory u).
- assert(Cut:lower<=clock fin)by(pose proof(Ya7 _ _ _ _ _ _ _ _ Inside Prep Body);lia).
rewrite(f_equal fst End:memory s=memory fin),(OpF u en fin ev rec v SiteU ActU CurU Layout Gap Inside SameE Body Cut _ Af).
now rewrite(f_equal fst SameE:memory en=memory u). }
pose proof(path_mapped _ _ _ _ Map At)as Mx.
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
assert(Mz:mapped z).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dz&_&_&_&_&_&Cz&_).
split;[rewrite<-Cz;exact(proj1 Mx)|rewrite<-Dz;exact(proj2 Mx)]. }
assert(Sz:Yx z=Yx s)by exact Same.
destruct(YfGH s z ev rec Sz Ms Mz Ps)as(Pz&Oz).
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qi7.Ydxo u s(strlit "cur_cont")(proj1 Mu) (proj2 active_writer_table)(proj2 ProofBatch0066.Qi7.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qi7.Ydxo u s(strlit "ev")(proj1 Mu) (proj1 active_writer_table)(proj1 ProofBatch0066.Qi7.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Active. }
assert(WhereZ:forall c,Yep z ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n rec+104<=w2n c/\w2n c<w2n ev))by(intros c O;exact(Where c(Ou c(Os c(Oz c O))))).
destruct(YfZ6 z x ev rec w Mz Mx Curz Snapshot Store Layout Gap Pz WhereZ)as(Px&Ox&Kx).
destruct(YfZ5 z x rec w Curz Snapshot Store)as(Gx&_).
assert(Mzs:memory z=memory s)by exact(f_equal fst Same).
assert(Mud:memory u=memory done_)by exact(f_equal fst OutData).
assert(F8:forall j,(j=8 \/j=232) ->memory x(ev+n2w j)%w=memory done_(ev+n2w j)%w).
{ intros j J;rewrite(Kx j ltac:(destruct J as[-> | ->];auto)),Mzs,(Ops j J),Mud;reflexivity. }
assert(F88:memory x(ev+n2w 88)%w=memory done_(ev+n2w 88)%w)by(rewrite(Kx 88 ltac:(auto)),Mzs,K88s,Mud;reflexivity).
exists ev,rec,l;rewrite Gx.
split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|split;[exact Px|split]]]]]].
- intros c O;exact(WhereZ c(Ox c O)).
- split.
+intros base cap B8 B232;apply Pl;unfold Yj in*;[rewrite<-(F8 8(or_introl eq_refl));exact B8|rewrite<-(F8 232(or_intror eq_refl));exact B232].
+unfold Yj in*;rewrite F88;exact L88.
Qed.
End QcTK.
Module Qux.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qao QdD Qob QJ Qab Qcf Quq QG Qjh.
Open Scope N_scope.
Import Qjd Qjt.
Import Qjz Qng QjS Q3G.
  Definition Yib {F}(start:state 64 F)(cut:N):=forall x en r fin ev rec msg,cut<=clock x ->reached QG.entry_call start Yce x ->reached QG.entry_call start prologue en ->Yl en=Yl x ->YqA x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->Yb65 r ->cut<=clock fin ->Yj en ev 112=Word msg ->~YiO en msg ->Yfti en.
Lemma Y4A {F}(start:state 64 F)low high:low<=high ->Yib start low ->Yib start high.
Proof.
intros Le Sites x en r fin ev rec msg Cut Origin Site Frame Root Fr Floor Gap Run End Time Ptr Busy.
exact(Sites x en r fin ev rec msg ltac:(lia)Origin Site Frame Root Fr Floor Gap Run End ltac:(lia)Ptr Busy).
Qed.
End Qux.
Module QcTL.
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
Import QOh QbWd QbWf QZ QT Qag Qa2 QfX Qd3 Qhj Qcl Qjd Qaa QbL Qao QfI QaG QbK QaU QQ Qwk Qac QjS QdD QbBw QbAh QJ Qab Qaj QY QN QG QbAl Qlw QzL Qf0 Qae QaW Q2m.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)Ynl)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiPk input ctxt s0 k s t ev rec ret cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YcC s ev rec -> (forall a,Yep s ev a ->scratchStart<=w2n a) -> (forall a,Yep s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall en,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->forall r z,evaluate(prologue,en)=(r,z) ->Yah r ->clock t<=clock z ->forall a,Yep s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yxs en a) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yhu s ev cut ->scratchStart<=w2n cut ->YgL6 t ev/\ YcC t ev rec/\(forall a,Yep t ev a ->Yep s ev a) /\ memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\ memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YVb _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YfGF s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\ forall a,Ye3 ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yl st));rewrite Hst;change(Yil z(strlit "evm_empty")).
refine(YtF _ en z _ _ _ B);change(empty_word(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YoS st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YMp st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
pose proof(YaP _ _ _ _ Site)as Zt;rewrite Run,B in Zt;cbn[snd]in Zt.
specialize(Move en Site Entry rr z B Flow Zt).
destruct(YK6 _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Ye3 ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YI _ _ _ _ B Men)as Mz.
pose proof(YI _ _ _ _ Run Ms)as Mt.
destruct(YfGG input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YE;rewrite Glo;exact Ev)Fr Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A)) (fun a A=>Move a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yn z hp)by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->Ye3 ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,Yep z ev a ->memory t a=memory z a)by(intros a A;exact(Kt a(Yf8V z ev rec hp a(Yfg z ev rec Pz)Fr Hpz Rlow A))).
split.
2:{
split;[|split;[|split;[|split]]].
- apply(Yoi z t ev rec Pz(YA3 z t Mz Mt));[|exact Keep].
intros low(h&H&L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(Y8c z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
}
assert(Fen:Yhu en ev cut).
{ unfold Yhu,Yj;rewrite Mem;exact Fresh. }
destruct(YgLC input ctxt s0 k en z rr ev rec cut D M Ren ltac:(unfold YE;rewrite Glo;exact Ev)Fr Pen(fun a A=>Move a(or_introl(Oen a A)))Fen High B Flow)as(l&data&Lo&Buf&Header&Slot&Data&Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i[0;16] ->Yj t l i=Yj z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold Yj;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End QcTL.
Module QcTM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qav Qjd Qao Qjt Qcg QbH QbO QaI Qdj Qfa Qfm QbBx QJ Qfp QN.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Local Example prepare_heap_checks:check_marks[]Ya0=true/\Yg2 Ya0=true/\ excludes_site YmN YmT Ya0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
      End QcTM.
Module QcTN.
Import QcSu QcTF QcTG Qi6 QcTI QcTK QcTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qoj Qaa QaU QbL QaG SiteTracker QbO QY QwG.
Import Qxp QUQ QPW Qag Qcl QhK Qak QZ QT Qao Qai QdD Qob Qaf QJ Qab Qcf QN QG Qi7 Qjd Qjt Qfg QQ Qah Qac Qjz Qng QjS QcP.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT Qah QQ QbO Qac Qai Qaf QJ QY QN QG Qak QZ Qao QaG QdD QjS QcK QcP Qaj.
Import Parameters.
Import extra.
Import Qfg Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 Qi7 QbB2 Qai Qcf QcP Qab QbO.
Import Qjd SiteTracker.
Import Qjt Qaa QjS QaG QQ QbL Qdu Qaj QdD QG QJ Qaf QN QT QY QaU QUQ Qao Qag Qcl Qjz QZ Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qcl Qag Qao QG QJ Qaf QN QT QY Qj6 QaP QaU Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qaa Qob Qoj Qo6 QoS QjS Qi7 Qjt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QJJ Qux.
Local Opaque evaluate Yi guestAst.
Theorem YiPl input ctxt s0 k cut x en r fin ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Y1a start cut ->Yib start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yl en=Yl x ->evaluate(prologue,en)=(r,fin) ->Yah r ->cut<=clock fin ->forall cell,w2n rec<=w2n cell ->Yxs en cell.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiPU input ctxt s0 k x cut D U P Setters Auth Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YJ _ _ C0 _ _ Site).
destruct(Ydxr start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
intros cell Later.
destruct(classic(YiO en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(Yayr en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Yhqw en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->Yek(w2n w)(globals en) ->Yxs en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
Qed.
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
Import SourceSemantics.
Import Parameters.
Import Q8L QbWd QZ QT Qag Qcl Qjd Qaa QbL Qao QfI QaG Qah Qhq QbK QQ QaI Qwk Qac Qai QbBx QjS QdD Qaf Qfg Qlp QJ Qab Qaj QgM Qcf QN QG Qi7 Qak Qaz QY QcTL QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qux.
Local Opaque evaluate Yi guestAst.
Theorem YiPm input ctxt s0 k x y ev rec cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yce x ->evaluate(Qcf.start_call,x)=(None,y) ->empty_word x ->YE x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YcC x ev rec -> (forall a,Yep x ev a ->scratchStart<=w2n a) -> (forall a,Yep x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall a,Yep x ev a ->w2n rec<=w2n a) ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Y1a start cut ->Yib start cut ->cut<=clock y ->Yhu x ev(rec+n2w 103)%w ->YgL6 y ev/\ YcC y ev rec/\(forall a,Yep y ev a ->Yep x ev a) /\ memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w/\memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w/\ memory y(ev+n2w 88)%w=memory x(ev+n2w 88)%w.
Proof.
intros D start M At Call Empty Act Cur Fr Gap Rlow Pk Scr Out Bound U P Se Auth Sites Time Fresh.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YI _ _ _ _ Call Mx)as My.
pose proof(evaluate_clock _ _ _ _ Call)as Le.
pose proof(Yeqq _ _ _ _ _ Call)as Tick.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
destruct(Qhq.YeNt)as(ps&Fn).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|exact Tick]]. }
assert(Act2:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qcf.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
pose proof(path_mapped _ _ _ _ M Act2)as Men.
assert(MG:Yx entry=Yx x)by reflexivity.
destruct(YfGH x entry ev rec MG Mx Men Pk)as(Pen&Oen).
assert(High:scratchStart<=w2n(rec+n2w 103)%w).
{ rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
assert(Move:forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->forall r z,evaluate(prologue,en)=(r,z) ->Yah r ->clock last<=clock z ->forall a,Yep entry ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yxs en a).
{ intros en Here Frame r z Run Good Z a A.
change(cut<=clock last)in Time.
refine(YiPl input ctxt s0 k cut x en r z ev rec D U P Se Auth Sites(N.le_trans _ _ _ Time Le)At Act Cur(reached_trans _ _ _ _ _ _ Act2 Here)Frame Run Good(N.le_trans _ _ _ Time Z)a _).
destruct A as[Own|[-> | ->]];[exact(Bound a(Oen a Own))| |];destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YiPk input ctxt s0 k entry last ev rec ret(rec+n2w 103)%w D M Act2 Empty Act Cur Fr Gap Rlow Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))Move Body Fresh High)as(Log&Pl&Ol&K8&K232&K88).
split;[exact Log|].
pose proof(YI _ _ _ _ Body Men)as Ml.
destruct(YfGH last(set_locals(locals x)last)ev rec eq_refl Ml My Pl)as(Py&Oy).
split;[exact Py|split;[intros a A;exact(Oen a(Ol a(Oy a A)))|split;[exact K8|split;[exact K232|exact K88]]]].
Qed.
Theorem YiPn input ctxt s0 k lower head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->YIT head.
Proof.
intros D start U P Setters Rows Sites At Time ev rec Ev Cur.
pose proof(proj1(YmU start lower(lower+1)ltac:(lia)Rows))as Auth.
pose proof(YiPf input ctxt s0 k lower D U P(proj2 Rows))as Auth136.
pose proof(YiPe input ctxt s0 k lower D U P(proj2 Rows))as Fields.
pose proof(YiPb input ctxt s0 k lower D U P Setters(YiPd input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
destruct(YcMG _ _ C At)as(x&y&Cl&Cy&Xt&Call&End).
assert(Cx:=YJ _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YE in Ev;rewrite Eq in Ev,Cur.
rewrite(Yap _ _(proj1 active_writer_table)(Qcf.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yap _ _(proj2 active_writer_table)(Qcf.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(YiPj input ctxt s0 k x lower D U P Setters Auth136(proj2 Rows)OpF ltac:(lia)Xt)as(ev' &rec' &l&Evx&Curx&Fr&Rlow&Gap&Px&Where&Pl&L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(YeQ input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,Yep x ev a ->scratchStart<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,Yep x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)by(intros a A;destruct(Where a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(YiPV input ctxt s0 k x(lower+1)D U P(Yiv _ _ Setters)Auth ltac:(lia)Xt)as(e&r&E&R&_&_&_&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Bound:forall a,Yep x ev a ->w2n rec<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(YI _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YiPm input ctxt s0 k x y ev rec(lower+1)D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out Bound U P(Yiv _ _ Setters)Auth Sites ltac:(lia)Fresh)as((q&data&Above&_&_&Handle&Ptr&Cap) &Py&Oy&K8&K232&K88).
destruct(YfGH y head ev rec End My Mh Py)as(Ph&Oh).
pose proof(f_equal fst End:memory head=memory y)as Mhy.
assert(Slot:Yj head ev 88=panSem.Word l)by(unfold Yj in*;rewrite Mhy,K88;exact L88).
exists l;refine(conj Ph(conj _(conj Slot(conj(fun a A=>Scr a(Oy a(Oh a A)))_)))).
- intros base cap B8 B232;apply Pl;unfold Yj in*;[rewrite<-K8,<-Mhy;exact B8|rewrite<-K232,<-Mhy;exact B232].
- unfold Yj in*;rewrite Mhy in Slot|- *.
rewrite Handle in Slot;injection Slot as<-.
split;[exact Cap|intros d Read;rewrite Ptr in Read;injection Read as<-;exact Above].
Qed.
End QcTN.
Module QcTO.
Import QcTH.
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
Import QG Qai Qcf QJ Qaf QT QN Qah QQ Qao QaI QaG QY Qab Qa5 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaR Qbr Qkh QxX QhF QhK Qaa Qam QQ QaH QaM.
Import Q1X Qfg QbI QazE QdY Qaij QbO ProtectedGlobal Qa2 QaX Qap QaA Qdj.
Theorem YiPo input ctxt s0 k lower x ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiPZ start lower ->reached QG.entry_call start Yce x ->YE x ev ->lower<=clock x ->Yad x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybdb start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(Ybdc start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeY5 input ctxt s0 k lower s D U P Site ltac:(lia))as(child&rec&Fr&Lo&Gap& (Ev&R&Empty&Stack) &Buf).
pose proof(YMz s post(YJ _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybl _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold YE in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbS _ _ _ _ _ _(YdJ z _ rec 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Bpost:Yad post child).
{ destruct(YaD YF preparation s)as(j&W).
destruct(YCs s post j(YJ _ _(proj1 M)_ _ Site)Run W)as[(Same&_)|(en&last&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
- exact(Yed s post child Same Buf).
- apply(Yed last post child End).
apply(Yjm en last child).
+exact(YbP _ _(@YnB _ _)_ depth_keeps_frame_floor en last _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Site Inside))Body).
+intros i I;apply(YiPa input ctxt s0 k lower Yf9P(fun ev a H=>or_intror H)D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
*pose proof(Ya7 _ _ _ _ _ _ _ _ Inside Run Body);lia.
*exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+exact(Yed s en child Same Buf). }
apply(Yjm z x child);[now rewrite G| |exact(Yed post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
unfold Ynv in I;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcTO.
Module QuC.
Import QcSu QcTF QcTG QcTH QcTO.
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
Import Qpm QZ QT Qag Qcc QcP Qch QdJ Qea Qd3 Qkh Qcl Qjd Qaa Qlu Qjt QaG QbI Qah QoS Qhz Qng Qo6 QbK QaU QQ QbO QaI Qmx Qdj QkA Qac Qai QaA Qbn Qgk QnL QjS QdD Qob QoV Qee Qjz Qaf Qfg Qlp QJ Qab QgM Qcf Ql0 Qb4 QY QN QG Qap QdY Qkp Qoj Qlw Qf0 Qi7 QoZ Qak Qaz Qjh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qux.
Local Opaque evaluate Yi guestAst.
Theorem YHZ input ctxt initial k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in setter_tables_from start(lower+1) ->Y1a start lower ->Yib start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall s,lower<=clock s+1 ->reached QG.entry_call start Yb5r s ->Yn2 s.
Proof.
intros D start Setters Auth Sites U P.
apply(YcMH input ctxt initial k lower D).
- intros x Time At;exact(YiPU input ctxt initial k x lower D U P Setters Auth Time At).
- intros x en fin r ev rec Cut Origin Site Frame Root Record Floor Gap Run End Time.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:YqA en ev rec)by(change(YqA(Yl en)ev rec);rewrite Frame;exact Root).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YwE;destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yj en ev 112)as[msg]eqn:Ptr;destruct(classic(YiO en msg))as[Quiet|Busy].
+destruct(Ycyj en fin r(YJ _ _ C0 _ _ Site)Run)as[Ev Cur].
destruct Re as(E&C&T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold Yj;rewrite(YfWf input ctxt initial k en ev msg(rec+n2w 16)%w r fin D Site E Record ltac:(lia)ltac:(left;lia)Ptr Quiet Run End);exact T.
+destruct(YiPW input ctxt initial k x lower D U P Setters Auth Cut Origin)as(e&cursor&E&R&Fresh).
rewrite(proj1 Root)in E;injection E as<-;rewrite(proj1(proj2 Root))in R;injection R as<-.
assert(FreshEn:Yhu en ev(rec+n2w 16)%w).
{ apply(Yuq x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
refine(YfR1 input ctxt initial k lower x en r fin ev rec D U P FreshEn Cut Origin Site Frame Root Record Floor Gap Run End Time _(Y3M(rec+n2w 16)%w ltac:(lia))).
exact(Sites x en r fin ev rec msg Cut Origin Site Frame Root Record Floor Gap Run End Time Ptr Busy).
Qed.
Theorem YiPp input ctxt s0 k cut x en r fin ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Y1a start cut ->Yib start cut ->cut<=clock x ->reached QG.entry_call start Yce x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yl en=Yl x ->evaluate(prologue,en)=(r,fin) ->Yah r ->cut<=clock fin ->Yg3M ev a ->w2n ev<=w2n a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiPU input ctxt s0 k x cut D U P Setters Auth Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YJ _ _ C0 _ _ Site).
destruct(Yj en ev 112)as[msg]eqn:Ptr;destruct(classic(YiO en msg))as[Quiet|Busy].
- exact(Yg3y input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(YiPW input ctxt s0 k x cut D U P Setters Auth Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YwE;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhu en ev(rec+n2w 16)%w).
{ apply(Yuq x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ydxr start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Scopes:forall w,scratchStart<=w2n w ->Yek(w2n w)(globals en) ->Yxs en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(YfR3 input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:Yek(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YJ _ _ Ce _ _ AtY).
assert(Target:b=YhM)by(rewrite(Qch.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yg3w input ctxt s0 k site y args ls rt ev a o z D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y3M a Above)Eval Good).
Qed.
Theorem YiPq input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yf9O start lower ->setter_tables_from start(lower+1+1) ->Y1a start(lower+1) ->Yib start(lower+1) ->forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y4m head.
Proof.
intros D start U P Depth Setters Auth Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
apply(Yg44 input ctxt s0 k lower D U P).
- intros s t ev Site E Time Run a A;destruct(YaD YF preparation s)as(j&W).
destruct(YCs s t j(YJ _ _(proj1 M)_ _ Site)Run W)as[(Eq&_)|(en&fin&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
+now rewrite(f_equal fst Eq:memory t=memory s).
+destruct(Yd82 input ctxt s0 k lower s D U P Site ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(child&rec&Ev&Fr&Cur&Lo&Gap).
unfold YE in E,Ev;rewrite Ev in E;injection E as<-.
assert(Cut:lower<=clock fin)by(pose proof(Ya7 _ _ _ _ _ _ _ _ Inside Run Body);lia).
rewrite(f_equal fst End:memory t=memory fin),(Depth s en fin child rec v Site Ev Cur Fr Gap Inside Same Body Cut a A).
now rewrite(f_equal fst Same:memory en=memory s).
- intros x y ev At E Time Call a A;pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(YYg input ctxt s0 k lower x ev D U P At ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeQ input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
assert(Cells:Yd4 ev)by(apply Ylw;rewrite<-(proj2 Mx);apply(Ycm x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(YetK ev rec a Fr Gap A))as Outside.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yeqq _ _ _ _ _ Call)).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(classic(Yko x ev))as[Q|B].
+exact(proj2(Yd8N en last ev rec ret Mx Empty E Cur Fr Gap Q Body)a Outside).
+assert(Entry:reached Yce x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yah rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(Ya7 _ _ _ _ _ _ _ _ Sub Body Do)as T.
destruct A as(i&Ii& ->).
assert(Hi:w2n ev<=w2n(ev+n2w i)%w)by(assert(Ib:i<=232)by(cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia).
refine(YiPp input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur(QY.reached_trans _ _ _ _ _ _ At(QY.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
left;right;exists i;split;[cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];tauto|reflexivity]. }
exact(proj2(Y2x en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem YiPr input ctxt s0 k lower head ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiPZ start lower ->Y1a start(lower+1) ->Yib start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->YE head ev ->Yad head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YcMG _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:YE x ev).
{ unfold YE in*;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(Yap _ _(proj1 active_writer_table)(Qcf.start_call,x)(proj1 Mx)eq_refl _ _ Call)in Active;exact Active. }
pose proof(YiPo input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(YYg input ctxt s0 k lower x ev D U P Xt ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(YeQ input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
apply(Yed y head ev End).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yeqq _ _ _ _ _ Call)).
pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(Yad last ev).
destruct(classic(Yko x ev))as[Q|B].
- exact(Ydc8 en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached Yce x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(Yjm en last ev);[exact(Yb69(Yh guestFn_frame_start)en last _(proj1 Mx)ltac:(vm_compute;reflexivity)Body)| |exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:Ye3 ev rec a).
{ unfold a;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;unfold Ynv in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yah rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(Ya7 _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold Ynv in I;rewrite Yo by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(YiPp input ctxt s0 k(lower+1)x pen rr z ev rec a D U P(Yiv _ _ Setters)Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur(QY.reached_trans _ _ _ _ _ _ Xt(QY.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(Y2x en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End QuC.
Module QcTP.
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
Import Qmq QcC Qjn Qhb Qfk Q8L Qat Qy9 QbR QaE Qb8 QeG QcKY QJx Qgz Qb4 Qar Qau Qae Qa7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst.
  Theorem YiPs {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws item kb address:let s:=Yc8 head in Yn2 s ->YIT head -> (forall b len,YV item b len ->w2n b+len<=w2n tx) ->YbQ s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ych s ws bs ->Yt4 bs tx msg item -> (forall b len,YV item b len ->YU log YP b len) ->w2n log<=w2n tx ->Yj7 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->forall ev rec tail,YaI s ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Bound Prefix Place New Journal End(prior&State&Floor)ev rec tail Chain.
assert(Before:forall w q,Yaz s w q ->forall b len,YV q b len ->w2n b+len<=w2n tx).
{ intros w q Live b len Seg.
destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->).
exact(Bound b len Seg). }
split.
- exists ws,item;refine(conj New(conj Place(conj(proj1 Prefix)_))).
exact(YFS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix).
- split;[intros w q Live;destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->);exact Journal|].
split.
+intros _ w q Live p r I b len Rel.
pose proof(Yi1B head b Root Fields ev rec tail Chain p r I b len Rel);lia.
+exists address,(w2n tx),prior;refine(conj(N.le_refl _)(conj State(conj Floor _))).
intros h q Top ReadyQ Reg b len c k[(_&p&r&I&Rel)|(Above&w&it&Live&Seg)]S.
*pose proof(Yi1B head b Root Fields ev rec tail Chain p r I b len Rel);lia.
*pose proof(Before w it Live b len Seg);lia.
Qed.
Theorem YiPt {F}(old head:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws item kb hp oldTx oldMsg address:let s:=Yc8 head in Yn2 s ->YIT head ->Yaz old ws item ->Yn old hp ->w2n hp<=w2n tx ->YbQ s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ych s ws bs ->Yt4 bs oldTx oldMsg item -> (forall b len,YV item b len ->YU log YP b len) ->w2n log<=w2n tx ->Yj7 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->forall ev rec tail,YaI s ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields(top&H&_&_&Low&Ready)Ptr Early Prefix Place Gaps Journal End Live ev rec tail Chain.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
pose proof Prefix as(_&_&_&_&_&_&_& (_&_&_&_&TF&FM&_) &_).
pose proof(Yi18 old hp bs oldTx oldMsg tx msg item Gaps(proj2(proj2(proj2(proj2 Ready))))Early ltac:(lia))as New.
refine(YiPs head bs pl rows n bo arr tx log buf msg fence first ws item kb address Root Fields _ Prefix Place New Journal End Live ev rec tail Chain).
intros b len Seg.
pose proof(YlB old hp ws item Low Ready b len(or_intror Seg))as(_&_&Fit);lia.
Qed.
End QcTP.
Module Qud.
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
Import QPE QYy QbVa Qat QDz Qvk QaE QxQ QeG Qo5 QfL Qar Qau Qae Qbs Qb3.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YAh(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YlP s t ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep).
pose proof Prefix as((hp&H&A&Cap&_) &_).
pose proof Op as(G&D&Byte&K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yn;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(YtW s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- refine(YgJB s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+unfold Yn;now rewrite G.
+intros;now rewrite G.
+intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(Yzk s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner B L Op Rows).
Qed.
  Theorem YiPu(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in 88<=w2n log ->w2n log+YP<=w2n tx ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall item address inner,Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yt4 bs tx msg item ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner -> (forall c k,YV item c k ->YU log YP c k) -> (forall r,List.In r inner ->Yau(YV item)r) ->Ycc s t bs tx msg fence first/\ YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner/\ exists post,Yo1 t ws post kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg post/\forall hp,Yn s hp ->YoX hp item post) ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder Low After(RT&item&address&inner&Cache&Gaps&Loc&High&Rows&Sep)Read.
assert(Clear:forall r,List.In r inner ->Yau(YV item)r).
{ intros q I b len c k Seg;exact(Sep q I b len c k(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(Keep&Next&it&Pc&New&Grow).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(H&_&_&_&Tx&Fence&Msg&Bound&_).
specialize(Grow hp H).
split;[exact(Keep X RT)|].
exists it,address,inner;refine(conj Pc(conj New(conj _(conj _(conj Next _))))).
- exact(Grow log YP Low ltac:(vm_compute;discriminate)ltac:(lia)Loc).
- intros b len Part.
destruct RT as(h&_&_&_&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
destruct(Bounds b len Part)as(Min&Size&End).
exact(Grow b len Min ltac:(lia)End(High b len Part)).
- intros q I b len c k Part Seg.
destruct Part as[P|[P|P]].
+exact(Sep q I b len c k(or_introl P)Seg).
+exact(Sep q I b len c k(or_intror(or_introl P))Seg).
+pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
destruct(YJa s hp q c k Rq Seg)as(Lc&Width&End).
pose proof(proj1 Rq)as Base;change(2701131776<=w2n(Yq q))in Base.
assert(Apart:forall d size,YV item d size ->YU c k d size).
{ intros d size Hit;destruct(Clear q I d size c k Hit Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)End Apart b len P);[right|left];assumption.
Qed.
End Qud.
Module QcTQ.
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
Import QcC Qhb Qfk Qat QDz Qvk Qey Qcv QeG QYA Qgz QSs QeK QaQ Qae Qlt QeY QnA Qnn Qau.
Open Scope N_scope.
  Lemma YiPv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h os fs ws owns:YgV s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->YgV t bs pl rows n bo arr tx log builder msg fence first h os fs ws ->YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_) (Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_) (h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yn in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Ywf s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Ywf s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Ywf s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique Bounds'))))))))))))))).
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.
Theorem YiPw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (forall ws item,Yaz s ws item ->Ych s ws bs ->Yt4 bs tx msg item ->Yaz t ws item/\Ych t ws bs) ->Yfk s t bs tx msg fence first -> (forall address lo inner,YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner -> (Ycx s bs tx msg fence first frames ->forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yau(YcK s p)q) ->YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcK t p b len -> (Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcK s u b len) \/ (forall base,Yn s base ->w2n base<=w2n b)) ->YfX bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros builder((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)CC Move Rows Step.
destruct(CC ws item Cache Place Gaps)as(Live&Placed).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
assert(Same:forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
{ intros owns Own;destruct(Move owns Own)as(more&Rt&Sub).
exact(Yet t bs tx msg fence first owns more Rt Sub). }
split;[|exact Same].
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(Same _ Tables))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev0)|New].
- exact(High Old ws item Cache u v Hit b len Prev0).
- intros d size Seg _;right.
destruct Cache as(h&H&_&_&Min&Ready).
exact(N.le_trans _ _ _(proj2(proj2(YlB s h ws item Min Ready d size(or_intror Seg))))(New h H)). }
assert(Clear:Ycx s bs tx msg fence first frames ->forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yau(YcK s p)q).
{ intros Res p v I q Hit b len c k Part Seg.
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first inner q Ext Hit hp old fresh warm Lay))as Rq.
refine(Apart hp q(proj1 Lay)Rq(Reg q Hit)b len c k(or_introl _)Seg).
split;[exact Res|exists p,v;auto]. }
destruct(Rows address lo inner Prev Clear)as(nextP& (rn&Data) &Floor).
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YDQ t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Ya8 t top h q r Q Ready Eq);subst q.
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Prev0|New].
+exact(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_introl Prev0)Seg).
+right;exact(N.le_trans _ _ _(YRL s hp r c k Rq Seg)(New hp(proj1 Lay))).
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
refine(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_intror _)Seg).
split;[exact Above|exists ws,item;auto].
Qed.
Theorem YiPx {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (forall ws item,Yaz s ws item ->Ych s ws bs ->Yt4 bs tx msg item ->Yaz t ws item/\Ych t ws bs) ->Yfk s t bs tx msg fence first -> (forall address lo inner,YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcK t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcK s u b len) ->YfX bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros builder Head CC Move Rows Step.
refine(YiPw s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move(fun a l i R _=>Rows a l i R)_).
intros Res p r I b len Rel;left;exact(Step Res p r I b len Rel).
Qed.
Theorem YiPy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (forall ws item,Yaz s ws item ->Ych s ws bs ->Yt4 bs tx msg item ->Yaz t ws item/\Ych t ws bs) -> (forall hp os fs hot,YgV s bs pl rows n bo arr tx log builder msg fence first hp os fs hot ->YgV t bs pl rows n bo arr tx log builder msg fence first hp os fs hot) -> (forall address lo inner,YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcK t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcK s u b len) -> (exists ws item,Yaz s ws item/\Yaz t ws item) /\ YfX bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros builder Head CC Layout Rows Step.
split.
{ pose proof Head as((ws&item&Gap&Place&Cache&_) &_).
exists ws,item;exact(conj Cache(proj1(CC ws item Cache Place Gap))). }
refine(YiPx s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC _ Rows Step).
destruct Head as(_&_&_&address&lo&prior&Low&R&Fl&Apart).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
intros owns Own;exists owns;split;[|auto].
exact(YiPv s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm owns Lay(Layout hp old fresh warm Lay)Own).
Qed.
End QcTQ.
Module QcTR.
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
Import Qlt QcC Qhb Qfk Qat Qvk Qnn Qab QeG Qo5 Qgz QcTQ QeK Qae.
Open Scope N_scope.
Definition Yqr {F}(s t:state 64 F):Prop:=forall hp ws item next,Yn s hp ->Yaz s ws item ->Yaz t ws next ->YoX hp item next.
Lemma YiPz {F}(s t:state 64 F)ws item next:Yaz s ws item ->Yaz t ws next -> (forall hp,Yn s hp ->YoX hp item next) ->Yqr s t.
Proof.
intros A B Keep hp w i j H C D.
destruct(live_cache_unique s ws item w i A C)as(E&G);subst w i.
destruct(live_cache_unique t ws next ws j B D)as(_&Eq);subst j.
exact(Keep hp H).
Qed.
Lemma YiQ0 {F}(x a u y:state 64 F):Yl a=Yl x ->Yl y=Yl u ->Yqr a u ->Yqr x y.
Proof.
intros Entry End Move.
change(Yqr(Yl x)(Yl y));rewrite<-Entry,End;exact Move.
Qed.
Theorem YiQ1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (forall ws item,Yaz s ws item ->Ych s ws bs ->Yt4 bs tx msg item ->Yaz t ws item/\Ych t ws bs) ->Yfk s t bs tx msg fence first -> (forall address lo inner,YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcK t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcK s u b len) ->YfX bs pl rows n bo arr tx log buf msg fence first t next/\ Yqr s t.
Proof.
intros builder Head CC Move Rows Step.
split;[exact(proj1(YiPx s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move Rows Step))|].
destruct Head as((ws&item&Gap&Place&Cache&_) &_).
refine(YiPz s t ws item item Cache(proj1(CC ws item Cache Place Gap))_).
intros hp H b len _ _ _ Clear;exact Clear.
Qed.
End QcTR.
Module Qkf.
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
Import QcC QYy Qat Qvk QaE QcTR QeG QfL QaQ Qar Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Definition Ygv:Type:=(table_instance* (N*word 64))%type.
Definition Yrz(tx:word 64)(tag:Ygv):N:=N.max(w2n tx) (fst(snd tag)).
Definition Ydh {F}(stamp:Ygv)(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb(X:word 64->N->Prop):=let builder:=BuilderKeyBuffer buf in YZ s bs tx msg fence first X/\ exists item address inner,Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg item/\ (forall c k,YV item c k ->YU log YP c k) /\ (forall b len,X b len ->forall c k,YV item c k ->YU b len c k) /\ YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx stamp)inner/\ (forall q,List.In q inner ->Yau(fun b len=>X b len \/Yop ws item b len)q) /\ item=fst stamp/\ address=snd(snd stamp).
Section Fixed.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pack:=(fun x:state 64 F=>Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Pin:=(fun stamp(x:state 64 F)=>Ydh stamp x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YYB x:Pack x ->exists stamp,Pin stamp x.
Proof.
intros(R&item&address&L&P&G&J&H&Rows&Sep).
exists(item,(0,address));split;[exact R|].
exists item,address,L;unfold Yrz;cbn[fst snd];rewrite N.max_0_r;exact(conj P(conj G(conj J(conj H(conj Rows(conj Sep(conj eq_refl eq_refl))))))).
Qed.
Lemma Y8U stamp x:Pin stamp x ->Pack x/\Yaz x ws(fst stamp).
Proof.
intros(R&item&address&L&P&G&J&H&Rows&Sep&Eq&_).
subst item;split;[|exact(proj1(proj2 P))].
split;[exact R|].
exists(fst stamp),address,L;refine(conj P(conj G(conj J(conj H(conj _ Sep))))).
destruct Rows as(reg&Data&Low).
exists reg;split;[exact Data|].
intros ptr Registered;exact(N.le_trans _ _ _(N.le_max_l _ _) (Low ptr Registered)).
Qed.
Lemma YiQ2 x y:Pack x ->(forall stamp,Pin stamp x ->Pin stamp y) ->Pack y/\Yqr x y.
Proof.
intros Pre Keep;destruct(YYB x Pre)as(stamp&Initial).
destruct(Y8U stamp y(Keep stamp Initial))as(Post&End).
split;[exact Post|].
refine(YiPz x y ws(fst stamp) (fst stamp) (proj2(Y8U stamp x Initial))End _).
intros base Top b len Min Size Bound Clear;exact Clear.
Qed.
End Fixed.
End Qkf.
Module QlU.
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
Import Qud Qkf Qab QPE QbVa Qat QaE QxQ QfL Qau Qae Qbs.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pin.
Context(stamp:Ygv).
Local Abbreviation Pack:=(Ydh stamp).
Lemma Yvv(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YlP s t ->Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep&Stable).
pose proof Prefix as((hp&H&A&Cap&_) &_).
pose proof Op as(G&D&Byte&K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yn;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(YtW s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _(conj Sep Stable)))))).
- refine(YgJB s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+unfold Yn;now rewrite G.
+intros;now rewrite G.
+intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(Yzk s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx stamp)inner B L Op Rows).
Qed.
Lemma pinned_frame(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl t=Yl s ->Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(Yvv s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(Yfe1 s s t Eq);repeat split;intros;reflexivity.
Qed.
End Pin.
End QlU.
Module QmM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhU QZY QPE Qyx Qbmx QLm QbNG Qat QT Qag QU QbFB QfX QaF QfE QaE QaU QbF8 QQ Qbd QaA Qb9 Qcp QJ Qab Qaj QfL Qud QrL QgM QnA QN Qap QKH Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiQ3(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl t=Yl s ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(YAh s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(Yfe1 s s t Eq);repeat split;intros;reflexivity.
Qed.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Lemma YiQ4(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:let Q:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t)) ->Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaD YF Yz s)as(j&W).
pose proof(Yix _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgS s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXi _ s _ z op rv C Cen Hop DL Run)|exact(YfXQ _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(pinned_frame cacheTag t(set_locals(locals s)z)bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXj _ s _ z op exn C Cen Hop DL Run)|exact(YfXR _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)as(RT&item&address&items& (Placed&Cache) &Gaps&Loc&High&Rows&Sep).
destruct(YiC t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yup entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(pinned_frame cacheTag last u bs pl rows n bo arr tx log buf msg fence first ws kb X Before After End).
split;[exact(Yjg entry last bs tx msg fence first X RT D B Keys ltac:(intros;apply Words;lia))|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+apply(Yhn entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Words;change(w2n Yy)with scratchStart in Max;lia.
+refine(YyK ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia.
+apply(Yfut bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yrz tx cacheTag)items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.
Lemma YiQ5(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->refund_path s t ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Path(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
split.
{ clear -Path RT;revert RT.
induction Path as[x y(G&D&B&K)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J];intro R.
- apply(Yjg x y _ _ _ _ _ _ R D B);[intros;now rewrite G|exact K].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(Yt1 stmt x y ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Low).
refine(Yjg x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yjg x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- exact(J(IH R)). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhn s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(Ygwc s t Path);lia.
- exact(YH4 s t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Path Prefix).
- exact(YH5 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End TrackCache.
End QmM.
Module QcTS.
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
Import QU QaF QcX Qcn FrameIterationWork QbU Qam QjO QaA QaB QaZ QJ Qab QN Qyy Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiQ6 {F} root(start s t:state 64 F):code s=Yi ->reached root start YR s ->evaluate(YR,s)=(None,t) -> (exists mid fin,reached root start Ybq mid/\evaluate(Ye2,YaX s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\evaluate(Ybq,mid)=(None,fin) /\t=YcU s fin(strlit "done")) \/ (exists pc u,let call:=Ybg(YaX s)pc in reached root start Yz call/\ evaluate(Yz,call)=(None,u) /\t=Ykr s u pc/\ eval s(Ybb(strlit "ev")0)=Some pc/\forall j,~YbE s t j).
Proof.
intros C At E;destruct(YbMR _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya1 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start Ye2(YaX s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMS _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaD YF Yz(Ybg(YaX s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahW(Ybg(YaX s)pc)u n C Call N);unfold Ybg,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcU,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaD YF Ybq last)as(j&J);destruct(YahV _ _ _ Dl Right J)as(-> &_).
exists pc,u;split;[exact Path|split;[exact Call|split;[reflexivity|split;[exact Pc|]]]].
intros j0(m&final&k&Sel&Done&_).
lazymatch type of Left with evaluate(_,_)=(None,?mid0)=>change(evaluate(Ye2,YaX s)=(None,mid0))in Left end;rewrite Left in Sel;injection Sel as<-.
change(Ya last(strlit "done")(n2w 1))in Done.
unfold Ya in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
End QcTS.
Module QcTT.
Import Qcn QaA Qap QbVn Qb9 Qb4i Qbs Qae Qcp Qat Qm4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QoD Qy9 QaF FrameIterationWork Qa5 QbU Qcs QaE Qbr QaR QQ QaI Qb8 Qac Qaf QJ Qab QhE Qb5k QN.
Import QcTS Qcn QjO Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section PrefixFloor.
Context {F:Type}(head:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(low:N)(Live:state 64 F->Prop).
Let P:state 64 F->Prop:=YhG bs pl rows n bo arr tx log buf address msg fence first low.
  Lemma YiQ7(a out:state 64 F) (op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped a ->Ycp a ->Ye5 a op ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,out) ->P a ->P out.
Proof.
intros Before After M(ev&rec&Fe&Small&Gap&Stack)Price Fetch Call LiveA.
pose proof LiveA as(_& (_&_&_&_&_&_& (hp&_&_&_&Hp&Al&Hi&_) &_) &_).
destruct(YGE a out ev rec hp op Price Fetch M Fe Small Gap Stack Hp Hi Call)as(_&K&W).
pose proof(YgJW a out ev rec op M Fe Stack Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(Yer2 a out hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first low LiveA _(J Qm4.journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))Before After).
constructor;[exact Hp|unfold Yn;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
Qed.
Definition YiQ8 {G}(x y u:state 64 G)pc:=y=Ykr(dec_clock x)u pc/\ eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ forall j,~YbE(dec_clock x)y j.
Definition YiQ9:=forall x y,live_history Live head x ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->Live x ->Live y ->P x -> (forall j,YbE(dec_clock x)y j ->P y) /\ (forall pc u,let a:=Ybg(YaX(dec_clock x))pc in reached driver head Yz a ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->lower<clock u ->YiQ8 x y u pc ->P a -> ~YetU a ->forall op:word 8,eval a Yar=Some(ValWord(w2w op)) ->Ycp a -> ~Ye5 a op ->P u).
Theorem YiQA:mapped head ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->P head ->(forall a,Live a ->Ycp a) ->YiQ9 ->forall z,live_history Live head z ->Yan Yaq z=true ->lower<clock z ->P z.
Proof.
intros M Low Before After Addr Seed Placed Steps z History On Time.
assert(Frame:forall x y:state 64 F,Yl y=Yl x ->P x ->P y)by(intros x y E;exact(YWL x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(Frame head(Yc8 head)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
specialize(IH Enabled ltac:(lia)).
destruct(Steps x y Previous Past Enabled Run On Time Lx(Ly On)IH)as(Child&Dispatch).
destruct(Qb8.Ye8 x Enabled)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as At.
destruct(YiQ6 driver head _ _(YJ _ _(proj1 M)_ _ At)At Run)as[(mid&fin&Site&Sel&Done&E&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+destruct(YaD YF Ybq mid)as(j&W).
apply(Child(12+j)).
exists mid,fin,j;exact(conj Sel(conj Done(conj E(conj End(conj W(conj eq_refl(or_introl eq_refl))))))).
+set(a:=Ybg(YaX(dec_clock x))pc)in*.
pose proof(Frame x a eq_refl IH)as Pa.
eapply(Frame out);[reflexivity|].
apply(Yeti bs pl rows n bo arr tx log buf address msg fence first low Before After a out(path_mapped _ _ _ _ M Site)Body Pa).
intro Miss.
destruct(YTW a out Body)as(op&Fetch).
assert(Stack:Ycp a).
{ destruct(Placed x Lx)as(ev&rec&Fr&Small&Gap&S).
exists ev,rec;exact(conj Fr(conj Small(conj Gap(YiC x a ev rec eq_refl S)))). }
destruct(classic(Ye5 a op))as[Price|Rest].
*exact(YiQ7 a out op Before After(path_mapped _ _ _ _ M Site)Stack Price Fetch Body Pa).
*exact(Dispatch pc out Site Body eq_refl Time(conj eq_refl(conj Pc NC))Pa Miss op Fetch Stack Rest).
Qed.
End PrefixFloor.
End QcTT.
Module QvL.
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
Import QaC QhH QCN QhU Qb4n Qoh QbVd QFh QeB Qat QZ Qag QvH QaF Qao QaV QlY Qaz0 QyX QyM QaE Qbg QlE Qey QQ Qac Qog Qcp QJ QcJu Qgz QcTQ QeK QaQ QN Qar QG Qay Qbx Qgb Qae QbEE Qnn QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example counter92:YTH(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YwU input ctxt s0 k s bs tx log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->w2n(YD bs)+64<=w2n log.
Proof.
intros D start M Site Bs Ts J BT.
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YBH input ctxt s0 k st _ s bs tx D Visit From Bs Ts BT)as(j&Fit&_&Name).
destruct(proj1 journal_globals_fixed)as(Stable&All).
rewrite(proj2(Yaj _ _ All _ _ _ _(proj1(path_mapped _ _ _ _ M Visit))Stable From))in J.
rewrite J in Name;injection Name as<-;exact Fit.
Qed.
Theorem YiQB input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 92)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcK t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcK s u b len) -> (exists ws item,Yaz s ws item/\Yaz t ws item) /\ YfX bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_&_&_&ad&low&prior&_& (rn&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).
pose proof Head as(_&_&_&z&l0&pri&_& (r0&ll&_&_& (h0&o&rr&_&_&_& (_&_&_&_&_&_&Name&_) &_) &_) &_).
pose proof(YwU input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(YLx input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(YkZ input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)Yz s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y8P input ctxt s0 k s t ev rec kb(YD bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&G&Mem).
pose proof(YTN s t _ M Fetch counter92 Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgJF bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YUK;lia|lia]. }
assert(Pt:Yn t hp)by(unfold Yn;rewrite G by(cbn;tauto);exact H).
refine(YiPy s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ _ _ Step).
- intros ws item Cache Place Gaps.
pose proof(Ylq s ws bs item Cache Place)as(_&Span).
destruct Cache as(h&H0&A0&Cap&L0&R).
pose proof(Yde s hp h H H0)as Eq;subst h.
pose proof(proj2(Yhyn input ctxt s0 k s ws kb D Site(proj1 R)Kb))as Bottom.
split.
+exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(YiR s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Call).
*intros c len q Seg Fit;apply Mem.
-- unfold YA,YUK in*;destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof R as(_&_&_&Room&Ready).
pose proof(YtS _ _ _ Ready _ _ Seg).
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(YlB s hp ws item L0 R c len Seg)as(_&_&End).
unfold YA in Fit;lia.
+destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
pose proof R as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(YrD s t ws bs l u tab P S);[now rewrite E|].
intros;apply Mem;[unfold YUK;lia|lia].
- intros h os fs hot Layout;pose proof(Yde s hp h H(proj1 Layout))as Eq;subst h.
refine(YrP s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot Layout Pt A(conj(N.le_refl _)Max)_ _ Dom Byte _).
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros q Cell;apply W.
*exact(YJf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
*exact(YtT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
*intros K1 K2.
destruct Cell as[I|[I|[I|(r&c&len&I&Seg&Fq)]]];unfold YA in*;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Region:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YD bs)64)by(left;apply QhH.active_key_region).
specialize(Away _ _ c len Region Seg);unfold YU in Away;lia.
- intros addr lo inner Rows.
refine(YgJG s t bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first lo inner Before After G J Dom Byte _ Rows).
intros top x Ptr;pose proof(Yde s hp top H Ptr)as Eq;subst top;exact(W x).
Qed.
End QvL.
Module QEd.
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
Import QbM Qbk QZ Qaa QMW Qbh Qab Qcv Qaz5 QaL QN QUm Qar Qau Qlr Qbov QaT Qa0 Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiQC {F}(s t:state 64 F)bs:=forall spec,List.In spec block_rows ->forall z h br,YaC z h br ->Yj s bs(record_offset spec)=panSem.Word(Yq br) ->Ycd(YV br)z s ->Yj t bs(record_offset spec)=panSem.Word(Yq br) /\ Ycd(YV br)z t.
Lemma YiQD {F}(s:state 64 F)bs:YiQC s s bs.
Proof. intros spec I z h br R Name Keep;exact(conj Name Keep). Qed.
Lemma YiQE {F}(s u v:state 64 F)bs:Yl v=Yl u ->YiQC s u bs ->YiQC s v bs.
Proof.
intros Frame P spec I z h br R Name Keep.
change(Yj(Yl v)bs(record_offset spec)=panSem.Word(Yq br) /\ Ycd(YV br)z(Yl v)).
rewrite Frame;exact(P spec I z h br R Name Keep).
Qed.
Lemma YiQF {F}(s u v:state 64 F)bs:YiQC s u bs ->YiQC u v bs ->YiQC s v bs.
Proof.
intros A B spec I z h br R Name Keep.
destruct(A spec I z h br R Name Keep)as(Nm&K).
exact(B spec I z h br R Nm K).
Qed.
Lemma YiQG {F}(s t:state 64 F)bs tx hp os fs ws:List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybj s hp r) ->List.NoDup(map Yq((os++fs)++ws)) ->w2n bs+80<dimword 64 ->Ycd(scan_kept s bs tx(os++fs))s t ->YiQC s t bs.
Proof.
intros Bl Tl Rd ND Fit Keep spec J z h br R Name Old.
split.
- rewrite(YhRF s t _ bs 80(record_offset spec)Keep(or_introl(conj eq_refl eq_refl))ltac:(pose proof(Yh03 spec J);lia)Fit);exact Name.
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix&tail&B&T& ->).
inversion T as[|spec0 mark sl ol Bound Nil];subst;inversion Nil;subst.
destruct(YAg _ _ _ B spec J)as(q&I& (_&Stamp) &_).
rewrite Name in Stamp;injection Stamp as Addr.
assert(Incl:List.In q((prefix++[mark])++fs))by(apply in_or_app;left;apply in_or_app;now left).
assert(Head:YV br(Yq br)88)by(left;auto).
pose proof(proj2(Ydn z h br _ _ R Head))as Room.
pose proof(w2n_lt h)as Cap.
assert(W:forall i,i<=80 ->Yj s(Yq br)i=Yj z(Yq br)i).
{ intros i Low;unfold Yj;apply(Old _ _ _ Head).
unfold YA;rewrite Yo by lia;lia. }
assert(Same:br=q).
{ pose proof(Yrl s hp q(Rd q Incl))as Read.
rewrite<-Addr in Read;unfold YC0,YPF in Read.
rewrite !W in Read by lia.
exact(eq_trans(eq_sym(Yrl z h br(YaQ z h br R)))Read). }
subst br;intros b k a Seg Cell;refine(eq_trans(Keep b k a _ Cell)(Old b k a Seg Cell)).
right;right;exists q;split;[exact Incl|split;[|split;[|exact Seg]]].
+destruct Bound as((_&M) &_);change(Yj s bs 72=panSem.Word(Yq mark))in M.
change(Yq q<>theWord(Yj s bs 72));rewrite M.
rewrite<-!List.app_assoc in ND;apply(YeWN prefix _ q mark ND I);now left.
+destruct(YAg _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))as(codeRow&Ic& (_&Code) &_).
change(Yj s tx 40=panSem.Word(Yq codeRow))in Code.
change(Yq q<>theWord(Yj s tx 40));rewrite Code.
rewrite<-List.app_assoc in ND.
apply(YeWN(prefix++[mark])_ q codeRow ND);[apply in_or_app;now left|apply in_or_app;now left].
Qed.
End QEd.
Module QCP.
Import Qoq.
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
Import panLang.
Import QaC Qboo Qbk Qzv Qew Qat QZ QT QU Qboc QbS Qan Qaa QgI Qbou Qbow QboW Qey QKI QasH QMW Qai QbC QJ Qab Qcv QCB Qfi Qk3 QY QMw QZA QaL QaQ QN Qar Qau QG QwL Qlr Qae Qa7 QbA Qcy.
Open Scope N_scope.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque evaluate Yi guestAst.
  Definition YiQH {F}(s:state 64 F)bs(tx:word 64)(X:word 64->N->Prop) :=forall h r,Ybj s h r ->Yj s bs 72=panSem.Word(Yq r) ->forall b len,YV r b len ->w2n b<w2n tx ->X b len.
Definition mark_step {F}(s t:state 64 F)bs tx:=forall X,YiQH s bs tx X ->YiQH t bs tx X.
Lemma YLC {F}(s t:state 64 F)bs tx:Yl t=Yl s ->mark_step s t bs tx.
Proof.
intros E X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 _)E).
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
- refine(Yl6 t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym(f_equal(@memaddrs 64 _)E)) (eq_sym(f_equal(@be 64 _)E))_).
intros;now rewrite Mem.
- unfold Yj in*;now rewrite Mem in Slot.
Qed.
Lemma YiQI {F}(s:state 64 F)(hp:word 64)top r q b k:Ybj s top q ->Yq q=Yq r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YV q b k ->YV r b k \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min&Ak&An&Ao&End&Shape).
destruct Shape as(pos&next&live&slots& ((F0&N0&O0) &K0&K1&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Lemma YiQJ {F}(s t:state 64 F)bs tx h top r q:Ybj s h r ->Yj s bs 72=panSem.Word(Yq r) ->Ybj t top q ->Yj t bs 72=panSem.Word(Yq q) ->w2n tx<=w2n h ->Yq q=Yq r -> (q=r \/w2n h<=w2n(array_keys(table_arrays_at q))) ->mark_step s t bs tx.
Proof.
intros R A Q B Low Eq Loc X Prior hp u Ru Slot p len Seg Early.
rewrite B in Slot;injection Slot as Same.
assert(q=u)by exact(Ya8 t top hp q u Q Ru Same).
subst u;destruct(YiQI t h hp r q p len Ru Eq Loc Seg)as[Old|New];[exact(Prior h r R A p len Old Early)|lia].
Qed.
Theorem YiQK input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(scope:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YdW en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X en dir packet) ->Ydf en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->YbG en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YA b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall addr,Ya en(strlit "addr")addr ->YnD en tx addr) ->YUA start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room ArgKey Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YWP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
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
pose proof(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YTz true)g ->Ya g(strlit "addr")addr ->Tables g ->YbG g msg ->YnD g tx addr ->evaluate(YTz true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(YgzV input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhT true)pre ->Tables pre ->Yn pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\YBc pre h buf Z/\YZ pre bs tx msg fence first owns/\YjX pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z&B&Diff0&NewLive&C&Rest);exists Z;exact(conj B(conj Diff0(conj NewLive(conj(proj1 Tb)C)))). }
destruct(Ygzt input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret D Sys At U Pair Ret RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Final&_).
exact(YiQJ en t bs tx hp h r q(YaQ en hp r Ready) (proj2 Bind) (proj1(proj2(proj2(proj2(proj2(proj2 Final)))))) (proj2(proj1(proj2 Final)))ltac:(lia)Eq Loc).
Qed.
Lemma YF2 {F}(s u t:state 64 F)bs tx:mark_step s u bs tx ->mark_step u t bs tx ->mark_step s t bs tx.
Proof. intros A B X H;exact(B X(A X H)). Qed.
Lemma YiQL {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YjX s bs tx msg owns X ->Ycd X s t ->mark_step s t bs tx.
Proof.
intros((h&os&fs&ws&H&_&_&BT&TF&_&_&_&_&_&B&T&W&Group&_) &hp&parts&records&zones&old&fresh&index&_&_&Bl&_&_&Ready&_)Cover Keep.
specialize(Cover h os fs ws H B T W Group).
destruct(YAg _ _ _ Bl YaJ ltac:(apply in_or_app;right;now left))as(r&I& (_&Field) &_).
change(Yj s bs 72=panSem.Word(Yq r))in Field.
pose proof(Ready r(in_or_app _ _ _(or_introl I))(or_introl I))as R.
destruct(YAg _ _ _ B YaJ ltac:(apply in_or_app;right;now left))as(other&J& (_&Nm) &_).
change(Yj s bs 72=panSem.Word(Yq other))in Nm.
rewrite Field in Nm;injection Nm as Eq.
assert(Old:Yj t bs 72=panSem.Word(Yq r)).
{ rewrite<-Field;unfold Yj.
assert(InBs:YA bs 80(bs+n2w 72)%w)by(unfold YA;rewrite Yo by(pose proof(w2n_lt tx);lia);lia).
destruct(Cover(bs+n2w 72)%w(or_introl InBs))as(b&k&A&C);exact(Keep b k _ A C). }
intros Z Prev top q Q Fld b len Seg Early.
rewrite Old in Fld;injection Fld as Addr.
assert(q=r).
{ refine(YGU s t hp top r q(YaQ s hp r R)Q(eq_sym Addr)_).
intros a C.
assert(Cell:YiD bs tx msg((os++fs)++ws)a).
{ right;right;right;exists other,(Yq r),88;split.
- apply in_or_app;left;apply in_or_app;now left.
- exact(conj(or_introl(conj Eq eq_refl))C). }
destruct(Cover a Cell)as(p&l&A&D).
exact(Keep p l a A D). }
subst q;exact(Prev hp r(YaQ s hp r R)Field b len Seg Early).
Qed.
End QCP.
Module QcTU.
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
Import QMW QEd QB6 QZA QN QUm Qau Qbov QaT Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiQM {F}(mid s:state 64 F)bs tx sources:w2n bs+72<dimword 64 ->YqN mid s bs tx sources ->YiQC mid s bs.
Proof.
intros Fit(h&os&fs&Bl&_&Ready&_&Keep)spec J z h0 br R Name Old.
pose proof(eq_trans(YhRF mid s _ bs 72(record_offset spec)Keep(or_introl(conj eq_refl eq_refl))(Yh03 spec J)Fit)Name)as Slot.
split;[exact Slot|].
destruct(YAg _ _ _ Bl spec J)as(cur&InB& (_&B) &_).
rewrite Slot in B;injection B as Addr.
pose proof(in_or_app os fs cur(or_introl InB))as I.
assert(Same:cur=br).
{ refine(YGU z s h0 h br cur(YaQ z h0 br R) (Ready cur I)(eq_sym Addr)_).
intros a C;refine(eq_trans(Keep(Yq br)88 a _ C) (Old _ _ a(or_introl(conj eq_refl eq_refl))C)).
right;right;exists cur;split;[exact I|left;auto]. }
subst cur;intros b k a Seg Cell.
exact(eq_trans(Keep b k a(or_intror(or_intror(ex_intro _ br(conj I Seg))))Cell)(Old b k a Seg Cell)).
Qed.
End QcTU.
Module QcTV.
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
Import Qbk QZ QMW Qbh Qab Qaz5 QaL QN QUm Qar Qau Qlr QaT Qa0 Qcy QCP Qbv QZA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YiQN {F}(s t:state 64 F)bs tx hp os fs ws:List.Forall2(YaU s bs)(block_rows++[YaJ])os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybj s hp r) ->List.NoDup(map Yq((os++fs)++ws)) ->w2n bs+80<dimword 64 ->Ycd(scan_kept s bs tx(os++fs))s t -> (forall r,List.In r os ->Yq r=Y8(memory s)bs 72 ->YaC s hp r) -> (forall r,List.In r os ->Yq r<>Y8(memory s)tx 40 ->forall a,YA(Yq r)88 a ->memory t a=memory s a) ->mark_step s t bs tx.
Proof.
intros Bl Tl Rd ND Fit Keep Fresh Header X Old h row R Field b len Seg Early.
destruct(YAg _ _ _ Bl YaJ ltac:(apply in_or_app;right;now left))as(q&I& (_&Stamp) &_).
change(Yj s bs 72=panSem.Word(Yq q))in Stamp.
rewrite(YhRF s t _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl))ltac:(lia)Fit),Stamp in Field.
injection Field as Addr.
assert(Q:YaC s hp q).
{ apply(Fresh q I);change(Yq q=theWord(Yj s bs 72));now rewrite Stamp. }
assert(row=q).
{ refine(YGU s t hp h q row(YaQ s hp q Q)R(eq_sym Addr) (Header q I _)).
destruct(YAg _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))as(codeRow&Ic& (_&Code) &_).
change(Yj s tx 40=panSem.Word(Yq codeRow))in Code.
change(Yq q<>theWord(Yj s tx 40));rewrite Code.
rewrite<-List.app_assoc in ND.
apply(YeWN os _ q codeRow ND I);apply in_or_app;now left. }
subst row;exact(Old hp q(YaQ s hp q Q)Stamp b len Seg Early).
Qed.
End QcTV.
Module QSQ.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qau QbW Qcy Qcv.
Import QPb Qar QBz.
Open Scope N_scope.
  Definition YiQO(dir buf limit:word 64)(keep:word 64->N->Prop)b len:=w2n dir<=w2n b/\ w2n b+len<=w2n limit/\ YU b len buf 64/\ forall p k,keep p k ->YU b len p k.
Definition Yyd {F}(s:state 64 F)dir buf limit keep:=forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b len,YV ix b len ->YiQO dir buf limit keep b len.
Lemma YiQP {F}(s t:state 64 F)dir buf limit keep:YrB s t ->Yyd s dir buf limit keep ->Yyd t dir buf limit keep.
Proof.
intros O W h r H N R;destruct(O h r H N R)as(h0&P&G&I);exact(W h0 r P G I).
Qed.
Lemma YiQQ {F}(s:state 64 F)dir buf limit keep:Yyd s dir buf limit keep ->YOl s dir limit.
Proof.
intros W h r H N R b len Seg;destruct(W h r H N R b len Seg)as(L&U&_);auto.
Qed.
Lemma YiQR {F}(s:state 64 F)dir buf limit keep hp ix:FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->YaC s hp ix ->(forall b len,YV ix b len ->YiQO dir buf limit keep b len) ->Yyd s dir buf limit keep.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(Ya8 s hp h ix q(YaQ s hp ix Ready)(YaQ s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.
End QSQ.
Module QcTW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QhH QrE QbW Qat Qks QZ QT Qag Qb7S QQm Qb7Y QbS Qaa QQ Qa9 QSQ Qbv Qb89 QCB Qk3 QaL Qar Qau Qay QBz QayE Qb7V Qb7T Qb7U Qb7W QaT Qae Qa7 QbA Qa0.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Theorem YiQS(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yal bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yn s hp ->Ybj s hp r ->Yj s tx 40=Word(Yq r) ->forall b len,YV r b len ->X b len) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) ->Yyd s dir buf tx reserve ->w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(Y8(memory s)tx 40) ->evaluate(body,s)=(Some(panSem.Return rv),t) -> (forall hp top,Yn s hp ->Yn t top ->YexY hp top X Y) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y t dir packet) /\ YrB s t/\ Yyd t dir buf tx reserve/\ Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(Yd6 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(Yexb s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&FM&MF&FP&_&Ts&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply QhH.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct(YexU s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top&KeptName&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Top as(top&Pt&Al&Grow).
assert(Addr:Y8(memory s)tx 40=Yq q).
{ unfold Y8;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yq q))in V;now rewrite V. }
rewrite Addr in RowFloor.
assert(NamedT:FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq item))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Live:YaC t top item).
{ pose proof(Span hp item H Named Ready60)as Window.
destruct Ready60 as(Base0&Wi&Wide&Old).
refine(conj Base0(conj Wi(conj Wide _))).
apply(Yf3 s t hp top _ _ _(table_lanes item)_ Old(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C.
destruct(YhH _ _ _ _ _ _ Old Base0 Wide b len Seg)as(Lo&Size&End).
destruct(Window b len Seg)as(Left&Right&_);apply(Keep b len a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(Yue s hp q c k Row Src);left;lia. }
destruct Accounts as(_&Base&AC);destruct(YKo s hp dir _ _ AC)as(ks&ns&ord&half&AT).
split;cycle 1.
{ split;[exact(Yeyd s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(YiQR t dir buf tx reserve top item NamedT Live(Span hp item H Named Ready60))|].
unfold Y8;rewrite(Keep tx 72(tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq&_)&_);destruct Dir as(_&_&LD&_);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k(or_intror(conj eq_refl eq_refl))S).
- unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
refine(Yeyg t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Live Guard)).
refine(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Pt(proj1 Grow)(or_introl eq_refl)KeptName _).
intros p len Piece a Cell;assert(Phys:YexV s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(YexW X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(Y6w X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(Y6w X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End QcTW.
Module QcTX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbS QcJ QaP QMW QCP Qfi Qb7k QaC QZ Qcv Qaa QaT QU Qa7 Qat Q8E QQ QN QbC QbA Qcy Qbk Qau Qar QJ Qae QbM QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiQT {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall h r,Yn t h ->YaC t h r ->Yj t bs 72=Word(Yq r) ->exists hp,Yn s hp/\YaC s hp r/\Yj s bs 72=Word(Yq r)) ->mark_step s t bs tx.
Proof.
intros(_&hp&parts&records&zones&old&fresh&index&H&_&Bl&_&_&Ready&_)Back X Prev h r R Name b len Seg Early.
destruct(YAg _ _ _ Bl YaJ ltac:(apply in_or_app;right;now left))as(q&I& (_&Stamp) &_).
change(Yj t bs 72=Word(Yq q))in Stamp.
pose proof(Ready q(in_or_app _ _ _(or_introl I))(or_introl I))as Q.
destruct(Back hp q H Q Stamp)as(h0&_&R0&Slot).
rewrite Name in Stamp;injection Stamp as Addr.
assert(r=q)by exact(Ya8 t h hp r q R(YaQ t hp q Q)Addr).
subst r;exact(Prev h0 q(YaQ s h0 q R0)Slot b len Seg Early).
Qed.
Theorem YiQU {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YBw p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(p,s)=(None,t) ->mark_step s t bs tx.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov h r Rt Bd.
destruct(Yexy s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Plain as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Rest).
assert(Own:YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,YaC s hp r ->(forall b len,YV r b len ->YU buf 64 b len) ->YC0 t(Yq r)=YC0 s(Yq r)).
{ intros rr Rdy A;assert(S:YV rr(Yq rr)88)by(left;auto).
pose proof(Ydn s hp rr _ _ Rdy S)as(_&End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yq rr)off=Yj s(Yq rr)off).
{ intros off O;unfold Yj;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);unfold YU in A;lia. }
unfold YC0,YPF;repeat rewrite W by(cbn;tauto);reflexivity. }
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ B Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yq q))in S.
assert(Kept:Yj t bs 72=Yj s bs 72)by(unfold Yj;apply Words;rewrite Yo by(pose proof(w2n_lt tx);lia);left;lia).
pose proof(Strong q InQ(or_introl Q))as Live.
rewrite Kept,S in Bd;injection Bd as Id.
assert(Away:forall b len,YV q b len ->YU buf 64 b len)by(intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)).
assert(E:r=q)by(rewrite<-(Yrl t h r Rt),<-Id,(Same q Live Away);exact(Yrl s hp q(YaQ s hp q Live))).
subst r;exact(Cov hp q(YaQ s hp q Live)S).
Qed.
End QcTX.
Module QcTY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbLE QW2 Qb3q Qb7v QaC QrE QcQ QEf QbW Qzv Q8E QeV Qb8A Qat QvZ Qeo Qks QT Qag Qb7Z QU QbS Qan Qaa Qah QatK Qb7k QgI QQ QcR Qac Qai ProtectedGlobal QJ Qcv QSQ Qbv Qb89 Qb7h QCB Qk3 Qcr Qar Qau QG QBz QayE Qb7V Qb7j Qb7T Qb7U QE1 Qae Qa7 Qcy Qauc Qg5 Qhu.
Open Scope N_scope.
Import panLang.
Import lemmas.
Import alignment.
Local Abbreviation allocation:=(YhT false).
Theorem YiQV(reserve:word 64->N->Prop) {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YBw p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->X buf 64 ->YB7 s bs X ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) ->Yyd s dir buf tx reserve ->evaluate(p,s)=(None,t) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X t dir packet) /\YrB s t/\ Yyd t dir buf tx reserve/\Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yey1 s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(Yd6 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(Yexy s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YKo s hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
assert(Ret:YaC t hp item).
{ destruct Ready60 as(Base&WidthI&Wide&Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes item)_ Live(N.le_refl _)WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named(conj Base(conj WidthI(conj Wide Live)))b len Seg);unfold YiQO,YU in*;unfold YA in C;lia. }
split;[|split;[exact(Yeyd s t hp hp item H Named Ready60 ltac:(now rewrite Gl)Ret)|split]].
- refine(Yeyg t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60(conj Ret Guard));[|now rewrite Gl].
refine(Yp0 s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)_).
intros b len Part a C;apply Words.
pose proof(Y6w X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len(or_intror Part))as Away.
unfold YA,YU in*;lia.
- apply(YiQR t dir buf tx reserve hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold Y8;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&Tx&_).
rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiQW(reserve:word 64->N->Prop) {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yg0 s t X in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b len,YV ix b len ->X b len) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) ->YbG s msg ->Yyd s dir buf tx reserve ->YzG s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y t dir packet) /\ YrB s t/\ Yyd t dir buf tx reserve/\YzG t/\Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yfoo initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(Yexv initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yd6 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YKo s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=fun b len=>YexV s hp dir registry R ks ns ord half parts records zones b len \/YV item b len \/ (b=tx/\len=72)).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,Yu5 keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(YexW X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:Yau(Yu5 keep buf)ix).
{ intros b n0 c k[[Phys|[Seg|TxSeg]]|BufReg]Piece;[|exact(Yeyh _ _(Pairs hp ix item H Name Named Ready Ready60)b n0 c k Seg Piece)|exact(IXapart _ _ _ _(or_intror(or_introl TxSeg))Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y6w X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeBC initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yap _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
assert(NamedT:FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq item))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaC t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0&Wi&Wide&Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes item)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg))C);specialize(Slab b len Seg);unfold YiQO,YU in*;unfold YA in C;lia. }
split;[|split;[exact(Yeyd s t hp top item H Named Ready60 NamedT Ret)|split;[exact(YiQR t dir buf tx reserve top item NamedT Ret(Span hp item H Named Ready60))|split]]].
- refine(Yeyg t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Yp0 s t hp top dir parts parts records zones Dir Ms Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:YexV s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a(or_introl Phys)C).
pose proof(Y6w X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold YA,YU in*;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(Ya8 t h top st item(YaQ t h st Rs)(YaQ t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=YdN ix arrays).
{ apply(Ya8 t h top ac _(YaQ t h ac Ra)(YaQ t top _ New)).
assert(NamedA:FLOOKUP(globals t)(Yaf false)=Some(ValWord(Yq ix)))by(rewrite(Yap _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(Yeyi s t hp top ix item _ Ready60 New eq_refl Origin(Pairs hp ix item H Name Named Ready Ready60)).
- unfold Y8;rewrite(Words tx 72 _(or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiQX(reserve:word 64->N->Prop)input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix ->YdW en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X en dir packet) ->Yyd en dir buf tx reserve ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YdW last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X last dir packet) /\ YrB en last/\ Yyd last dir buf tx reserve/\Y8(memory last)tx 40=Y8(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(YeyF input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(Yd6 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Yeo5 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YKo en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(YhV after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yn in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yap _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:YwS dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YkD en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in*;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(Yaf true)=Some(ValWord(Yq item))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaC last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base&W&Wide&Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 en last hp next _ _ _(table_lanes item)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros b len a Seg C;destruct(Slab b len Seg)as(LowDir&_);pose proof(YhH _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD&_);apply Keep;unfold YA in C;lia. }
split;[|split;[exact(Yeyd en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(Yeyg last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Yp0 en last hp next dir parts parts records zones Dir Me Dom Byte Hn(proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:YexV en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(Yexx X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(YexW X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_&_&End).
apply Keep;unfold YA in C;lia.
- exact(YiQR last dir buf tx reserve next item NamedT Ret(Span hp item H Named Ready60)).
- unfold Y8;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h&os0&fs0&ws0&Ptr&A&Lim&BT&TF&FM&MF&FP&_);unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcTY.
Module QcTZ.
Import QCP QcTX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import alignment.
Import panLang.
Import QbLD QbLF QbLE QW2 Qb82 QboQ Qc4S Qb7y Qb7n Qb8C Qb80 Qb7z QaC QrE Qb8B Qb7w Qb7x QcQ Qb7 Qbk QEf QbW Q8E Qc4R Qb8A Qew Qat QfA Qks QZ QT Qag Qb7Z QU Qqa Qaw QbS Qan Qaa Qah QgI Qb7l Qb6Y QI0 Qb87 QbLB QZW QQ QKI QcR QUN Qac Qai Qb8H QjH Qaf QJ QaW Qab Qcv QSQ QcTY Qbv Qb89 Qb4D Q4N QCB Qfi Qk3 QrW QY QMw QaL QN QQf Qar Qau QG QBz QayE Qb7V Qb7T Qb7U QaT Qae Qa7 QbA Qa0 Qcy.
Open Scope N_scope.
  Lemma Y4p {F}(s t:state 64 F)dir buf tx reserve:Yl t=Yl s ->Yyd s dir buf tx reserve ->Yyd t dir buf tx reserve.
Proof. intros E;exact(YiQP s t dir buf tx reserve(YDA s t E)). Qed.
Theorem YiQY(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yg0 s t X in mapped s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) -> (forall h r,Yn s h ->YaC s h r ->Yq r=dst ->forall c k,YV r c k ->X c k) ->List.In br(block_rows++[YaJ]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yiz s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yyd s dir buf tx reserve ->Yeyj s dst ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) -> (br=YaJ ->mark_step s t bs tx) /\ YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y t dir packet) /\ YrB s t/\ Yyd t dir buf tx reserve/\Yeyj t dst/\ Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(YeyH s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(Yd6 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Yeot s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(YeyG s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item0&Named&Width60&Ready60&Guard) &IX).
assert(E:hp=h)by(unfold Yn in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YKo s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybo s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya8 s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yq item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yap _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq item0))).
{ rewrite(Yap _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaC t top item0).
{ destruct Ready60 as(Base&Wi&Wide&Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes item0)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(YhH _ _ _ _ _ _ Live Base Wide b len Seg)as(L&Size0&End).
apply(Yk7 s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(YfH(YV item0)r)(Yeyh r item0 Separated)b len Seg). }
split.
{ intros ->.
pose proof Runtime as(h0&os0&fs0&ws0&Ptr&_&_&Low&High&FM&MF&FH&_).
assert(h0=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
refine(YiQJ s t bs tx hp top r q(YaQ s hp r Ready)_(YaQ t top q New)_ ltac:(lia) (eq_trans IdT(eq_sym Id))Origin).
- rewrite Id;exact D.
- rewrite IdT;change(Yj s bs 72=Word dst)in D;rewrite<-D;unfold Yj.
apply(W bs 80);[left;left;left;left;auto|unfold YA;rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
split;[|split;[exact(Yeyd s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(YiQR t dir buf tx reserve top item0 NamedT Ret(Span hp item0 H Named Ready60))|split]]].
- refine(Yeyg t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60(conj Ret Guard)).
refine(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:YexV s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(YexW X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L&Size0&End).
apply(Yk7 s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(YfH(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(Y6w X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(Ya8 t h top ix' item0(YaQ t h ix' ReadyI)(YaQ t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(Ya8 t h top r' q(YaQ t h r' ReadyR)(YaQ t top q New));congruence).
subst ix' r';exact(Yeyi s t hp top r item0 q Ready60 New(eq_trans IdT(eq_sym Id))Origin Separated).
- unfold Y8;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&TF&_);unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiQZ(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) -> (forall h r,Yn s h ->YaC s h r ->Yj s bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len) ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Yyd s dir buf tx reserve ->Yeyj s(Y8(memory s)bs 72) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->mark_step s t bs tx/\ YrB s t/\Yyd t dir buf tx reserve/\Yeyj t(Y8(memory t)bs 72) /\Y8(memory t)tx 40=Y8(memory s)tx 40/\exists Y,(forall b len,X b len ->Y b len) /\YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y t dir packet) /\ forall h r,Yn t h ->YaC t h r ->Yj t bs 72=Word(Yq r) ->forall b len,YV r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h&os&fs&ws&_&_&_&BL&TL&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ YaJ Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YpK s t bs(Yq q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YJM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaJ)=Word(Yq q))by(change(Yj(Yl en)bs 72=Word(Yq q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:Yiz en aw addr)by(change(Yiz(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,Yn en h ->YaC en h r ->Yq r=Yq q ->forall b len,YV r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(Yn(Yl en)hp)in P;now rewrite Entry in P|change(YaC(Yl en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:Y8(memory s)bs 72=Yq q)by(change(theWord(Yj s bs(record_offset YaJ))=Yq q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(YiQY reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaJ spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(Y4p s en dir buf tx reserve Entry Span)(Yeym s en _ Entry Away)Body)as(MarkStep&FinalIx&Origin&SpanF&ApartF&ReadF).
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(YeyH en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaJ spec _ aw addr(n2w 1)ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)as(Final&W&top&row&Hp&R&Id&All).
set(Y:=Yg0 en fin X)in*.
assert(Cell:Yj fin bs 72=Yj en bs 72).
{ unfold Yj;apply(W bs 80);[left;left;left;left;auto|unfold YA;rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:Y8(memory t)bs 72=Yq q).
{ change(Y8(memory(Yl t))bs 72=Yq q);rewrite Exit;unfold Y8;change(theWord(Yj fin bs 72)=Yq q);rewrite Cell;change(theWord(Yj en bs(record_offset YaJ))=Yq q);rewrite D;reflexivity. }
split;[exact(YF2 s en t bs tx(YLC s en bs tx Entry)(YF2 en fin t bs tx(MarkStep eq_refl)(YLC fin t bs tx Exit)))|].
split;[exact(YFG s en t(YDA s en Entry)(YFG en fin t Origin(YDA fin t Exit)))|].
split;[exact(Y4p fin t dir buf tx reserve Exit SpanF)|split;[rewrite BindT;exact(Yeym fin t _ Exit ApartF)|split]].
- change(Y8(memory(Yl t))tx 40=Y8(memory(Yl s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(YJM fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:YaC fin hp r)by(change(YaC(Yl t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:Yj fin bs 72=Word(Yq r))by(change(Yj(Yl t)bs 72=Word(Yq r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(Ya8 fin hp top r row(YaQ fin hp r Rf)(YaQ fin top row R));change(Yj en bs 72=Word(Yq q))in D;congruence).
subst r;exact All.
Qed.
Theorem YiQa(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaC s h r ->Yj s bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Yyd s dir buf tx reserve ->YsU s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx/\ YrB s t/\Yyd t dir buf tx reserve/\ YsU t bs/\ Y8(memory t)tx 40=Y8(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(YjX s bs tx msg owns X ->YjX t bs tx msg owns Y) /\YNa s t/\YeyQ t bs Y/\YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Yqj block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YLC s t bs tx Eq)|]. split;[exact(YDA s t Eq)|]. split;[exact(Y4p s t dir buf tx reserve Eq Span)|split;[exact(YMP s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>Y8(memory z)tx 40)Eq)|]]].
exists X;split;[auto|];split;[exact(YT9 s t bs tx msg owns X Eq)|];split;[exact(YEg s t Eq)|split;[exact(YeyR s t bs X Eq Cover)|]];exact(YJM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YJM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:Yiz en aw addr)by(change(Yiz(Yl en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,Yn en h ->YaC en h r ->Yj en bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(Yn(Yl en)hp)in Hp;now rewrite Entry in Hp|change(YaC(Yl en)hp r)in R;now rewrite Entry in R|change(Yj(Yl en)bs 72=Word(Yq r))in S;now rewrite Entry in S]. }
destruct(YiQZ reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(Y4p s en dir buf tx reserve Entry Span)(proj2(YMP s en bs Entry InitialSep))Exec)as(MarkStep&OriginM&SpanM&ApartM&WM&Y&Ext&Reg&Block).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out before _ D Root To),<-(Yks input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(Yd6 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(YrX fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(YeyI en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yd6 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec)as Am.
pose proof(YeyK input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(YeyL input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(YiQX reserve input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YJM fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(Y4p fin before dir buf tx reserve Next SpanM)RunW ltac:(lia))as(Done&OriginW&SpanW&WW).
assert(SepF:YsU fin bs)by(exact(conj(Y4V en fin Am OriginM(proj1(YMP s en bs Entry InitialSep)))ApartM)).
assert(SepW:YsU last bs).
{ apply(Yeyy before last bs OriginW);[|exact(Yeyz last bs tx msg fence first owns(proj1 Done))|exact(YMP fin before bs Next SepF)].
intros h r P0 R0[B0|N0]W Older.
- destruct(Bw h r P0 R0 B0)as(h0&Ptr&R&B1);exact(Older h0 r Ptr R(or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0&Ptr&R&N1);exact(Older h0 r Ptr R(or_intror N1)). }
split.
{ exact(YF2 s en t bs tx(YLC s en bs tx Entry) (YF2 en fin t bs tx MarkStep(YF2 fin before t bs tx(YLC fin before bs tx Next) (YF2 before last t bs tx(YiQT before last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done)Bw) (YLC last t bs tx Exit))))). }
split;[exact(YFG s en _(YDA s en Entry) (YFG en fin _ OriginM(YFG fin before _(YDA fin before Next) (YFG before last _ OriginW(YDA last t Exit)))))|].
split;[exact(Y4p last t dir buf tx reserve Exit SpanW)|split;[exact(YMP last t bs Exit SepW)|split]].
{ change(Y8(memory(Yl t))tx 40=Y8(memory(Yl s))tx 40);rewrite Exit,<-Entry;change(Y8(memory last)tx 40=Y8(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>Y8(memory z)tx 40)Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(Yey7 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me(proj1 Te)(Yd6 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(YT9 s en bs tx msg owns X Entry Cs)Ext Block Exec)as Cf.
apply(YT9 last t bs tx msg owns Y Exit).
exact(YeyO input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrX fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yd6 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)Y(YT9 fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(YBp s en t(YEg s en Entry)(YBp en fin t _(YBp fin before t(YEg fin before Next)(YBp before last t _(YEg last t Exit))))).
- exact(YeyI en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yd6 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec).
- exact(YeyK input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrX fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yd6 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)). }
split.
{ apply(YeyR last t bs Y Exit);intros hp r H R S.
destruct(YeyL input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrX fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yd6 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)hp r H R S)as(h0&P0&R0&S0).
exact(YeyR fin before bs Y Next Block h0 r P0 R0 S0). }
exact(YJM last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.
Theorem YiQb(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yrd false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaC s h r ->Yj s bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len) -> (forall h r,Yn s h ->YaC s h r ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq r)) ->forall b len,YV r b len ->X b len) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) ->YbG s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yyd s dir buf tx reserve ->YsU s bs ->evaluate(Yrd false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx/\ YrB s t/\Yyd t dir buf tx reserve/\YsU t bs/\Y8(memory t)tx 40=Y8(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(YjX s bs tx msg owns X ->YjX t bs tx msg owns Y) /\YB7 t bs Y/\YdW t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
destruct(Ye4p false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yiz g aw addr)by(change(Yiz(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaF=Some(ValWord nib));now rewrite En).
assert(SgT:=YJM s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yn g h ->YaC g h r ->Yj g bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yl g)hp)in Hp;now rewrite En in Hp|change(YaC(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yq r))in S;now rewrite En in S]. }
destruct(YiQa reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y4p s g dir buf tx reserve En Span)(YMP s g bs En InitialSep)Read ltac:(lia))as(MarkStep&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
assert(IndexA:forall h r,Yn a h ->FLOOKUP(globals a)(Yaf false)=Some(ValWord(Yq r)) ->YaC a h r ->forall b len,YV r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(YBp s g a(YEg s g En)(YBp g m a Origin(YEg m a After))h r P0 R0 N0)as(h0&H0&Ready0&Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yfol input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Yd6 g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (YnJ s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(YJM m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(YMP m a bs After SepM)as SepA.
destruct(YiQW reserve start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA RegA(YnJ m a msg After Sep)(Y4p m a dir buf tx reserve After SpanM)(proj1 SepA)Alloc)as(DoneI&OriginS&SpanZ&PairZ&WZ).
destruct(Yfoo start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (YnJ m a msg After Sep)Alloc)as(Done&top&ix&Ptr&IxR&NewCover&IxName).
assert(SepZ:YsU z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(Yeyz z bs tx msg fence first owns(proj1 DoneI))as(tab&Cell).
change(Yq r=theWord(Yj z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(Yfon start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0&H0&Ready0&B0).
destruct(OriginS h st P0 N0 Rs)as(h1&H1&St&SR).
unfold Yn in H0,H1;rewrite H0 in H1;injection H1 as<-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(Yq r=theWord(Yj a bs 72));now rewrite B0. }
split.
{ exact(YF2 s g t bs tx(YLC s g bs tx En) (YF2 g m t bs tx MarkStep(YF2 m a t bs tx(YLC m a bs tx After) (YF2 a z t bs tx(YiQT a z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DoneI) (Yfon start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc)) (YLC z t bs tx Exit))))). }
split;[exact(YFG s g _(YDA s g En) (YFG g m _ OriginM(YFG m a _(YDA m a After) (YFG a z _ OriginS(YDA z t Exit)))))|].
split;[exact(Y4p z t dir buf tx reserve Exit SpanZ)|split;[exact(YMP z t bs Exit SepZ)|split]].
{ change(Y8(memory(Yl t))tx 40=Y8(memory(Yl s))tx 40);rewrite Exit,<-En;change(Y8(memory z)tx 40=Y8(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>Y8(memory z)tx 40)After). }
exists(Yg0 a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(YT9 m a bs tx msg owns Y After(Track(YT9 s g bs tx msg owns X En Cs)))as Ca.
pose proof(Yfop start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(YrX m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yd6 m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (YnJ m a msg After Sep)Alloc Y Ca)as Cz.
apply(YT9 z t bs tx msg owns _ Exit).
exact(Yey6 z bs tx msg owns Y(Yg0 a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(YJM z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(Yey0 z t bs _ Exit);intros hp r H R[Field|Name]b0 len Piece.
- destruct(Yfon start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(YrX m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yd6 m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))Alloc hp r H R Field)as(h0&P0&R0&Field0).
left;exact(YeyR m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(Ya8 z hp top r ix(YaQ z hp r R)(YaQ z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
Theorem YiQc(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y u dir packet) /\ Yyd u dir buf tx reserve/\YsU u bs/\Y8(memory u)tx 40=Y8(memory en)tx 40/\YrB en u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x(Yh guestFn_idx_start_account)en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 en bs X ->Reg en X ->aligned 3 buf ->YbG en msg ->evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx/\ exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(YjX en bs tx msg owns X ->YjX t bs tx msg owns Y) /\YB7 t bs Y/\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>mark_step en a bs tx/\Reg a X/\(YjX en bs tx msg owns X ->YjX a bs tx msg owns X) /\YB7 a bs X/\YbG a msg).
set(Post:=fun a=>mark_step en a bs tx/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(YjX en bs tx msg owns X ->YjX a bs tx msg owns Y) /\YB7 a bs Y/\Reg a Y).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YJM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y4p u v dir buf tx reserve E Span)(conj(YMP u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YFG en u v OrU(YDA u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(Hist&T&Cx&Mk&A);split;[exact(YF2 en a b bs tx Hist(YLC a b bs tx E))|]. refine(conj(RegFrame a b X E T)(conj(fun Ce=>YT9 a b bs tx msg owns X E(Cx Ce))(conj(Yey0 a b bs X E Mk)(YnJ a b msg E A)))). }
assert(After:forall a b,Yl b=Yl a ->Post a ->Post b).
{ intros a b E(Hist&Y&Ext&Cx&C&T);split;[exact(YF2 en a b bs tx Hist(YLC a b bs tx E))|]. exists Y;exact(conj Ext(conj(fun Ce=>YT9 a b bs tx msg owns Y E(Cx Ce))(conj(Yey0 a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(After(Yl t)t(eq_sym(Id t))).
refine(YhSK false en buf Pre Post _ Me _ _ t ret KB(Fr en _(Id en)(conj(YLC en en bs tx eq_refl)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable)))))Run).
- intros a(Hist&T&Trk&I0&_);split;[exact Hist|]. exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as(Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiQV reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhSL a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YsU b bs).
{ apply(Yeyy a b bs Origin);[|exact(Yeyz b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFG en a b OrA Origin)))))).
split;[exact(YF2 en a b bs tx Hist(YiQU a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev))|].
refine(conj Rb(conj _(conj Cb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YeyP a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(Yks input ctxt s0 k out a _ D Root OA),<-(Yks input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yrd false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as(Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiQb reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(MarkStep&Origin&SpanB&SepB&WB&Y&Ext&Step&Covered&Done).
split;[exact(YF2 en a b bs tx Hist MarkStep)|]. exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered(conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFG en a b OrA Origin)))))))).
Qed.
End QcTZ.
Module QJo.
Import Qc4B.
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
Import SourceSemantics Parameters.
Import Qc4I QW2 Qb6W QazN Qc4W Qb7m Qb7o QaC Qih Qb7 QbW Qew Qat Qkb QfA Qp8 QZ QT Qag Qc4F Qb7Z Qc4H QU QbS Qan Qaa Qah QgI QAg Qb6Y QDm Qb8I Qb87 Qauv Qc4D Qc4Q Qc4E Qc4C QdL QQ Qa9 QcR Qac Qai QdZ Qb8H Qb7d Qaf QJ QaW Qc4J Qab QSQ QcTW QcTZ Qbv Qawi Q4N QCB Qfi Qk3 QY QaL QaQ QN QQf Qb6X Q6l Qb6V Qar Qau SiteTracker QG Qay QwL QBz QaT QfD QcA QbT Qae QazP QPY QFs Qat3.
Import Qeg QlW.
Open Scope N_scope.
  Definition YqM(reserve:word 64->N->Prop) {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=YdW u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X u dir packet) /\ Yyd u dir buf tx reserve/\YsU u bs/\w2n tx<=w2n(Y8(memory u)tx 40) /\named_storage_index_covered u X.
Lemma YPU(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yl v=Yl u ->YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YqM reserve v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Span&S&Ptr&Cov);split;[exact(YJM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(Y4p u v dir buf tx reserve E Span)|split;[exact(YMP u v bs E S)|]]].
split;[change(w2n tx<=w2n(Y8(memory(Yl v))tx 40));now rewrite E|exact(Yez3 u v X X(YDA u v E)(fun _ _ H=>H)Cov)].
Qed.
Theorem YiQd(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b YcB x ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YdW u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X u dir packet) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnW x u tx ->Yyd u dir buf tx reserve ->YrB u z/\ Yyd z dir buf tx reserve/\Y8(memory z)tx 40=Y8(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yd6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYV x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd Y2G)by(change(List.In cmd(map snd Ysk));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yaf flag)YeC6 cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&Storage&ix&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&Max&BT&TF&FM&MF&FP&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(YeYi u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yeya start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand(conj Ready60 Guard))as(top&more&rs&zs&Grow&Step&End&Live&GuardT).
split;[exact(Yeyd u z hp top ix H Named Ready60 ltac:(rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named)Live)|].
split.
- apply(YiQR z dir buf tx reserve top ix);[rewrite(Yap _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(YeYZ start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top&_parts&_rs&_zs&_&_&_&Keep).
unfold Y8;rewrite(Keep tx 72 _(proj1(proj2 Regions)));[reflexivity|unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia].
Qed.
Theorem YiQe(reserve:word 64->N->Prop) {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->YbG x msg -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->YlG YcB x Inv2(YuC YewG) ->evaluate(YcB,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&T) &Su) & (Slot&Fields) &Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(YPU reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(YxT u v bs tx buf arr msg owns X E Mk)]|exact(YnJ u v msg E Su)]|].
split;[split|];[change(Yj(Yl v)tx 16=Yj x tx 16);now rewrite E|intros aw H off I;change(Yj(Yl v)aw off=Yj x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yl v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlG YcB x Inv2 Qb6W.account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold Qb6W.account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeS YcB x site caller f args body ls rt(Yaa _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yda _ _ _ _ C Here)in Look.
unfold YuC in Vec;apply existsb_exists in Vec as(name&Ns&Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)Ysk).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[Ysk List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in*.
destruct(Frame(Yl caller)u eq_refl Pre)as((Avail&Su) &Ret&Early).
destruct Avail as(X&Inc&Facts).
destruct(proj1 Facts)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(Y0b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group&Cat).
pose proof(Yez1 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(YiQd reserve start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin&SpanT&Word).
pose proof(Yey3 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:YsU last bs).
{ apply(Yeyy u last bs Origin);[|exact(Yeyz last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n tx<=w2n(Y8(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(Yez3 u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(YewF start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep&Slot&Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yl last)eq_refl Old)|exact(CF last(Yl last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yl caller)u eq_refl Pre)Old(CF(Yl caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk&Buf&Prefix&Index&LC);split;[exact(Yexq start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(Yey3 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yey8 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(YewH start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L&U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlG YcB x Inv2(fun f=>YuC Qawi.scan_readers f||Qb6W.account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(YeFr YcB x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2(Yl z)z eq_refl).
apply(Y0Q YcB x Inv2 C(fun _=>false)_ Calls ltac:(intros p Bad;discriminate Bad)_ checked_account_scan_writers _ _ _(lr0 _ _)Run Logic.I).
apply(Frame2 x(Yl x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.
Theorem YiQf(reserve:word 64->N->Prop)input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->sourceBase<=w2n msg ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG x msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->Carry x ->evaluate(YcB,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0&Inc0&Initial&Mark0);pose proof(Yd6 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YJ _ _(proj1 M)_ _ Sx)as C.
refine(YiQe reserve start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Scan Range Msg(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev[Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||YuC[strlit "get_code"]f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(YeS YcB x site caller _ args cmd ls rt(Yaa _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yda _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(YhS3 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybt=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybt=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YhS2 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnJ x u msg Fr Stable)Ev ltac:(lia))as((Tf&Sf) &Obs).
destruct(YPU reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input&Span&Apart&ReadFloor&CovIx).
destruct(YxT x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX&Xb&Xp&IndexCov&LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(YiQc reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YDA u u eq_refl)))))Align(YnJ x u msg Fr Stable)Ev ltac:(lia))as(_&Y&Ext&LookupAfter&NewIndexes&Got&NewSpan&NewSep&Eq40&EndOrigin).
assert(FloorT:w2n tx<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:Yexo u bs tx Y)by(destruct MkX as(Key0&Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YhSG input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnJ x u msg Fr Stable)Ev ltac:(lia))as(_&Peer).
pose proof(YhS9 u fin bs tx msg fence first owns Y(proj1(YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yl fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(YxT fin(Yl fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(YPU reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(Yez3 u fin X0 Y EndOrigin Ext CovIx))))))|exact(YnJ fin(Yl fin)msg eq_refl Sf)]|].
pose proof(Yu2 x u fin tx(Yfd owns lo bs arr buf) (YE0 x u tx _ Fr)Obs)as(Dsc&W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold YuC in Code;apply existsb_exists in Code as(nm& [<-|[]] &E);apply bool_decide_spec in E;subst f.
pose proof(YeS YcB x site caller _ args cmd ls rt(Yaa _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yda _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X&Inc&T&Mk) &Sc) & (Slot&Fields) &Early).
destruct(YPU reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Y9L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(YxT(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover&Xb&Xp&Cov&LC).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct(Yexr u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_&Mf).
destruct(YiQS reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yexc u fin hp top X H T))as(Done&Origin&NewSpan&Eq40).
assert(FloorT:w2n tx<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:YsU fin bs).
{ apply(Yeyy u fin bs Origin);[|exact(Yeyz fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(YhS8 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(YhS8 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YB7 fin bs(Yg0 u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YhS5 u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YhS4 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YnJ(Yl caller)u msg eq_refl Sc)Ev)as Sf.
destruct(YhS0 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev)as((Slot' &Fields') &W).
enough(Old:Inv(Yl fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(Yg0 u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(YPU reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(Yez3 u fin X(Yg0 u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(YxT fin(Yl fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(YnJ fin(Yl fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;destruct(Words a A)as(_&_&_&_&base&len&Own&Word).
exact(eq_trans(W base len a Own Word(Selected a A))(Early a A)).
Qed.
End QJo.
Module QcTa.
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
Import SourceSemantics Parameters.
Import QW2 Qb82 QboQ Qc4S Qb7n QWX QaC QcQ Qb7 Qbk QbW Q8E Qc4R QeV Qew Qat QfA QZ QT QU Qqa Qaw QbS Qan Qaa Qah QgI Qb7l Qb6Y QI0 Qb87 QZW QaK QQ QKI QcR QUN Qac Qai QbC Qb8H ProtectedGlobal QjH Qaf QJ QaW Qab Qcv QSQ QcTZ QcTY Qbv QCB Qk3 Qcr Qoq QrW QY QMw QaL QN QQf Qar Qau QG Qlr QBz Qae Qa7 QbA Qcy Qauc Qg5 Qhu.
Open Scope N_scope.
  Theorem YiQg(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yrd false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaC s h r ->Yj s bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len) -> (forall h r,Yn s h ->YaC s h r ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq r)) ->forall b len,YV r b len ->X b len) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) ->YbG s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yyd s dir buf tx reserve ->YsU s bs ->(forall h b len,Yn s h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) -> (forall b len,K b len ->YU b len buf 64) -> (forall h r,Yn s h ->Ybj s h r ->Yj s bs 72=Word(Yq r) ->Yau K r) -> (forall h r,Yn s h ->YaC s h r ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq r)) ->Yau(Yu5 K buf)r) ->evaluate(Yrd false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycd K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
destruct(Ye4p false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yiz g aw addr)by(change(Yiz(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaF=Some(ValWord nib));now rewrite En).
assert(SgT:=YJM s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yn g h ->YaC g h r ->Yj g bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yl g)hp)in Hp;now rewrite En in Hp|change(YaC(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yq r))in S;now rewrite En in S]. }
destruct(YiQa reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y4p s g dir buf tx reserve En Span)(YMP s g bs En InitialSep)Read ltac:(lia))as(_&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
pose proof(proj1 Init)as(hs&os&fs&ws&Hs&Als&Ms&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&Wl&Gr&ND&OB).
destruct(Ybo s bs _ _ YaJ Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:Yj s bs 72=Word(Yq q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:Yn g hs)by(change(Yn(Yl g)hs);rewrite En;exact Hs).
assert(Cg:code g=Yi)by(change(code(Yl g)=Yi);rewrite En;exact C).
destruct(YhV(YTz false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm&Hm&HmB).
assert(KeepM:Ycd K s m).
{ destruct(Yqj block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2&fin2&before&last2&rv2&Mk&Entry2&In2&Exec2&Next2&_&Visit2&RunW&Exit2)].
- intros b len c Kb Cc;change(memory(Yl m)c=memory s c);rewrite Fm;change(memory(Yl g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=Yi)by(change(code(Yl en2)=Yi);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(Yl g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:Yao en2 bs 72(Yq q))by(change(Yao(Yl en2)bs 72(Yq q));rewrite Entry2;change(Yao(Yl g)bs 72(Yq q));rewrite En;exact Slot72).
destruct(YpK en2 fin2 bs(Yq q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3&fin3&v3&key3&Entry3&Exit3&_&T3&K3&V3&Body3).
assert(R3:Ybj en3 hs q)by(exact(Yzp en2 en3 hs q Entry3(Yzp g en2 hs q Entry2(Yzp s g hs q En Rq)))).
assert(H3:Yn en3 hs)by(change(Yn(Yl en3)hs);rewrite Entry3;change(Yn(Yl en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(Yl en3));rewrite Entry3;change(mapped(Yl en2));rewrite Entry2;change(mapped(Yl g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->YA b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_).
exact(Yk7 en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(YfH K q)Kq b len Kb)Cc). }
assert(He2:Yn en2 hs)by(change(Yn(Yl en2)hs);rewrite Entry2;exact Hg).
destruct(YhV(Yh guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb&Hf2&HbB).
assert(Hb:Yn before hb)by(change(Yn(Yl before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=Yi)by(exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out before _ D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ G Visit2))),<-(Yks input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit2)as TimeW;change(evaluate(YTz false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->YA b len c ->memory last2 c=memory before c).
{ intros b len c Kb(C1&C2);destruct(KBd hs b len Hs Kb)as(B1&B2&B3&B4).
assert(Lo1:w2n nib+64<=w2n c/\w2n YG<=w2n c)by(unfold lo in B4;lia).
apply(YkD before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(Yl m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(Yl before)c=memory s c);rewrite Next2;change(memory(Yl fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(Yl en3)c=memory s c);rewrite Entry3;change(memory(Yl en2)c=memory s c);rewrite Entry2;change(memory(Yl g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM&hp2&parts&records&zones&old&fresh&ai&Ptr&Dir&B&T&G2&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&_).
assert(hp2=hm)by(unfold Yn in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' &_&_&_&Hm' &AlM&_).
assert(hm'=hm)by(unfold Yn in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:YNa s m)by(exact(YBp s g m(YEg s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0&H0&R0&N0).
assert(h0=hs)by(unfold Yn in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:Yn a hm)by(change(Yn(Yl a)hm);rewrite After;exact Hm).
assert(RA:YaC a hm ai)by(change(YaC(Yl a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(Yaf false)=Some(ValWord(Yq ai)))by(change(FLOOKUP(globals(Yl a))(Yaf false)=Some(ValWord(Yq ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,Yu5 K buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hm).
{ intros b len[Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_);lia|unfold lo in L;change(w2n YG)with 2701132496 in L;lia]. }
destruct(YeBC start a z hm ai buf ret K M(Yab _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top&arrays&_&_&_&_&_&_&KeepZ).
intros b len c Kb Cc.
change(memory(Yl t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold YU in Sa;lia].
change(memory(Yl a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
Theorem YiQh(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y u dir packet) /\ Yyd u dir buf tx reserve/\YsU u bs/\Y8(memory u)tx 40=Y8(memory en)tx 40/\YrB en u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x(Yh guestFn_idx_start_account)en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 en bs X ->Reg en X ->aligned 3 buf ->YbG en msg ->(forall h b len,Yn en h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) -> (forall b len,K b len ->YU b len buf 64) -> (forall h r,Yn en h ->Ybj en h r ->Yj en bs 72=Word(Yq r) ->Yau K r) -> (forall h r,Yn en h ->YaC en h r ->FLOOKUP(globals en)(Yaf false)=Some(ValWord(Yq r)) ->Yau(Yu5 K buf)r) ->evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycd K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(YjX en bs tx msg owns X ->YjX a bs tx msg owns X) /\YB7 a bs X/\YbG a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en/\be a=be en/\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YJM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y4p u v dir buf tx reserve E Span)(conj(YMP u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YFG en u v OrU(YDA u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YT9 a b bs tx msg owns X E(Cx Ce))(conj(Yey0 a b bs X E Mk)(YnJ a b msg E A)))). }
assert(SameFr:forall a b,Yl b=Yl a ->Same a ->Same b).
{ intros a b E(G&Dm&Bm&Mm);split;[intro gk;change(FLOOKUP(globals(Yl b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(Yl b)=memaddrs en);rewrite E;exact Dm|split;[change(be(Yl b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(Yl b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
  pose proof Initial as(Ren&SpanEn&SepEn&_&_).
pose proof(proj1 Ren)as(hen&os&fs&ws&Hen&_&Mx&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&_).
destruct(Ybo en bs _ _ YaJ Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,YV q c w ->YU c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold YU in*;lia. }
destruct(proj2 Ren)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&_&ReadyAI&_&BufAI&_).
assert(hc=hen)by(unfold Yn in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a -> (forall h b len,Yn a h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) /\ (forall h r,Yn a h ->Ybj a h r ->Yj a bs 72=Word(Yq r) ->Yau K r) /\ (forall h r,Yn a h ->YaC a h r ->FLOOKUP(globals a)(Yaf false)=Some(ValWord(Yq r)) ->Yau(Yu5 K buf)r)).
{ intros a(Ga&Da&Ba&Ma).
assert(HA:forall h,Yn a h ->h=hen)by(intros h H;unfold Yn in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq&Wq&Wideq&Cq).
assert(Rqa:Ybj a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(Yl6 en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:Yj a bs 72=Yj en bs 72).
{ unfold Yj;apply Ma;rewrite Yo by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(Ya8 a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(Yj en bs 72=Word(Yq q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La&Wa&Widea&Ca).
assert(Raa:YaC a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(Yf3 en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold YU in A;destruct C;lia. }
assert(r=ai).
{ apply(Ya8 a hen hen r ai(YaQ a hen r R)(YaQ a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }
cut(Ycd K en(Yl t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(YhSK false en buf(fun a=>Pre a/\Same a)(fun a=>Ycd K en a)_ Me _ _ t ret KB(conj(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _(Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a(_& (_&_&_&Ma))b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
- intros p a b Piece Reach Key Ev(Ta&Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _(Id b));destruct(SameFr(Yl a)a(eq_sym(Id a))Sa0)as(Ga&Da&Ba&Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db&_&Bb&_).
split;[intro gk;rewrite<-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _(YvL gk 5)p _ a b _(proj1 Ma)Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiQV reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhSL a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YsU b bs).
{ apply(Yeyy a b bs Origin);[|exact(Yeyz b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFG en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YeyP a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key(Ta&Sa0)Ev.
pose proof(SameFr(Yl a)a(eq_sym(Id a))Sa0)as Sa.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(Yks input ctxt s0 k out a _ D Root OA),<-(Yks input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yrd false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa1).
pose proof(Moved a Sa)as(MB&M72&MAI).
pose proof(YiQg reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
Qed.
End QcTa.
Module Qda.
Import QCP QcTV Qab QEd.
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
Import SourceSemantics.
Import words alignment.
Import QW2 QazN QaC QhH Qb7 Qbk QbW QeV Qew Qat QfA Qp8 QZ QT Qag Qb7S Qb7Z QQm QU QbS Qan Qaa Qah QgI Qauv QQ Qa9 QcR Qbh Qac Qai QdZ QbC Qaf QJ Qcv QSQ QcTW QJo QcTa QcTZ Qbv QCB Qfi Qk3 Qcr Qoq QY Qbi QaL QN Qc5F Qc4b QUm QQf Q6l Qar Qau QG Qay QwL Qlr QBz QzN QaT QcA QbT Qae QbA QboM Qa0 Qcy QazP QPY.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yaf true)YeC6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition account_snapshot {F}(s t:state 64 F)bs tx:=YiQC s t bs/\mark_step s t bs tx.
Lemma Yji {F}(s:state 64 F)bs tx:account_snapshot s s bs tx.
Proof. exact(conj(YiQD s bs)(YLC s s bs tx eq_refl)). Qed.
Lemma Yd3 {F}(s u v:state 64 F)bs tx:Yl v=Yl u ->account_snapshot s u bs tx ->account_snapshot s v bs tx.
Proof.
intros E(B&M);exact(conj(YiQE s u v bs E B) (YF2 s u v bs tx M(YLC u v bs tx E))).
Qed.
Lemma Ycg {F}(s u v:state 64 F)bs tx:account_snapshot s u bs tx ->account_snapshot u v bs tx ->account_snapshot s v bs tx.
Proof.
intros(B&M)(C&N);exact(conj(YiQF s u v bs B C)(YF2 s u v bs tx M N)).
Qed.
  Theorem YiQi(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs tx buf arr dir hu os fs:memaddrs v=memaddrs u ->be v=be u ->Yn u hu ->List.Forall2(YaU u bs)(block_rows++[YaJ])os ->List.Forall2(YaU u tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybj u hu r) ->w2n bs+80<w2n tx ->w2n tx+72<w2n hu -> (forall h,Yn v h ->w2n hu<=w2n h) ->Ycd(scan_kept u bs tx(os++fs))u v ->YrB u v ->Yyd v dir buf tx reserve ->w2n tx<=w2n(Y8(memory v)tx 40) -> (forall h r,Yn v h ->Ybj v h r ->Yq r=Y8(memory v)bs 72 ->YaC v h r) ->YsU v bs ->YjC u bs tx buf arr ->YjC v bs tx buf arr.
Proof.
intros D Be Hu Bl Tr Rd BsTx TxHu Grow Keep Origin Span Floor Fresh72 Sep P hv old' fresh' ix Hv B' T' R' G' I'.
destruct(Origin hv ix Hv G' I')as(h0&H0&G0&I0).
assert(h0=hu)by(unfold Yn in H0,Hu;rewrite Hu in H0;now injection H0);subst h0.
destruct(P hu os fs ix Hu Bl Tr Rd G0 I0)as(S1&S2&S3).
pose proof(Grow hv Hv)as Le;pose proof(w2n_lt hu).
assert(Slot72:Y8(memory v)bs 72=Y8(memory u)bs 72).
{ change(theWord(Yj v bs 72)=theWord(Yj u bs 72));f_equal;apply(YhRF u v _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl)));lia. }
assert(Slot40:Y8(memory v)tx 40=Y8(memory u)tx 40).
{ change(theWord(Yj v tx 40)=theWord(Yj u tx 40));f_equal;apply(YhRF u v _ tx 72 40 Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia. }
  assert(KeptReady:forall r,List.In r(os++fs) ->Yq r<>Y8(memory u)bs 72 ->Yq r<>Y8(memory u)tx 40 ->Ybj v hv r).
{ intros r In N72 N40;destruct(Rd r In)as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yl6 u v hu hv _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In(conj N72(conj N40 S))))))C). }
  assert(Same:forall base specs rows p spec len,(base=bs/\len=80 \/base=tx/\len=72) ->(forall sp,List.In sp specs ->record_offset sp+8<=len) ->List.Forall2(YaU u base)specs rows ->(forall r,List.In r rows ->List.In r(os++fs)) ->List.In spec specs ->YaU v base spec p ->Ybj v hv p ->Yq p<>Y8(memory v)bs 72 ->Yq p<>Y8(memory v)tx 40 ->List.In p(os++fs)).
{ intros base specs rows p spec len Base Off Rows Sub Ins Rp Ready N72 N40.
destruct(Ybo u base specs rows spec Rows Ins)as(pre&r&post&Eq&Rr).
assert(Ir:List.In r rows)by(rewrite Eq;apply List.in_elt).
destruct Rp as((_&Gp) &_);destruct Rr as((_&Gr) &_).
assert(Cell:Yj v base(record_offset spec)=Yj u base(record_offset spec)).
{ pose proof(Off spec Ins);destruct Base as[(-> & ->)|(-> & ->)]; [apply(YhRF u v _ bs 80 _ Keep(or_introl(conj eq_refl eq_refl)));lia|apply(YhRF u v _ tx 72 _ Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia]. }
rewrite Cell,Gr in Gp;apply YhRG in Gp.
rewrite Slot72 in N72;rewrite Slot40 in N40.
assert(r=p).
{ apply(Ya8 v hv hv r p);[apply KeptReady;[exact(Sub r Ir)|rewrite Gp;exact N72|rewrite Gp;exact N40]|exact Ready|exact Gp]. }
subst r;exact(Sub p Ir). }
split;[exact S1|split;[|exact S3]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p&In&PS)]].
- exact(S2 _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
- exact(S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))Sg).
- pose proof(R' p In)as Rp.
destruct(classic(Yq p=Y8(memory v)bs 72))as[E72|N72].
{ exact(proj2 Sep hv ix p Hv G' I'(Fresh72 hv p Hv Rp E72)E72 b len c k PS Sg). }
destruct(classic(Yq p=Y8(memory v)tx 40))as[E40|N40].
{ pose proof(Yue v hv p b len Rp PS)as Above.
pose proof(proj1(proj2(Span hv ix Hv G' I' c k Sg)))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(YhRE _ _ _ _ B' In)as(spec&Is&Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))YezJ Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(YhRE _ _ _ _ T' In)as(spec&Is&Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))YezK Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.
Theorem YiQj(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X Y:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b YcB x ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YqM reserve z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnW x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YjC u bs tx buf arr ->(YQW u z tx/\account_snapshot u z bs tx) /\YjC z bs tx buf arr/\(forall a,YA tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rz as(InputZ&SpanZ&SepZ&FloorZ&_).
destruct(YiQd reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin&_&_).
pose proof(YhSU u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Fresh.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYV x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions&_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YeYi u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YeYZ start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(top&more&rs&zs&Grow&_&End&Keep).
assert(Rd:forall r,List.In r(os++fs) ->Ybj u hp r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(Eo:old=os).
{ apply(Ytw u hp hp bs _ old os B Bl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl I))))|intros r I;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(Ytw u hp hp tx _ fresh fs T Tl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror I))))|intros r I;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct Regions as(Bs&Trr&_).
assert(Kept:Ycd(scan_kept u bs tx(os++fs))u z).
{ intros b0 len a K C;apply(Keep b0 len a);[|exact C].
destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[exact Bs|exact Trr|exact(Sep r Ir b0 len S)]. }
assert(Grows:forall h',Yn z h' ->w2n hp<=w2n h').
{ intros h' P';pose proof(proj1 End)as Pt;unfold Yn in Pt,P';rewrite Pt in P';injection P' as<-;exact(proj1 Grow). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(MarkStep:mark_step u z bs tx).
{ refine(YiQN u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept _ _).
- intros r Ir;exact(Fresh hp r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r Ir _ a C;exact(Keep _ _ a(Sep r(in_or_app _ _ _(or_introl Ir))_ _(or_introl(conj eq_refl eq_refl)))C). }
split;[split;[exact(YhTC u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiQG u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiQi reserve u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanZ FloorZ(YhSU z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ)SepZ P).
Qed.
Theorem YiQk(reserve:word 64->N->Prop)input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydf u bs tx buf arr msg owns X ->YqM reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YjC u bs tx buf arr ->(YQW u fin tx/\account_snapshot u fin bs tx) /\YjC fin bs tx buf arr/\(forall a,YA tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx P.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YiQS reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yexc u fin hp top X H T))as(_&Origin&_&_).
set(key:=YD bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybj u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YU in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(YexU u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).
assert(Q40:Yq q=Y8(memory u)tx 40).
{ destruct Slot as(_&G40);change(Yj u tx 40=Word(Yq q))in G40;change(Yq q=theWord(Yj u tx 40));rewrite G40;reflexivity. }
assert(Kept:Ycd(scan_kept u bs tx(os++fs))u fin).
{ intros b0 len a K C;destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&N72&N40&S)]].
- apply(Keep bs 80 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)bs 80 c w BsOwn Sc).
- apply(Keep tx 72 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)tx 72 c w TxOwn Sc).
- assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(YcF u hu _ _ _ _ Live Lr Wide b0 len S)as(B1&B2&B3).
apply(Keep b0 len a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64 b0 len KeyOwn S)as Ap;unfold YU in*;lia.
+refine(proj2 Gr q r Iq Ir' _ b0 len c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
assert(Grows:forall h',Yn fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yn in Pt,P';rewrite Pt in P';injection P' as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(MarkStep:mark_step u fin bs tx).
{ refine(YiQN u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(lia)Kept _ _).
- intros r Ir;exact(YhSU u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong hu r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r J N40 a C.
assert(Ir:List.In r(os++fs))by(apply in_or_app;now left).
assert(S:YV r(Yq r)88)by(left;auto).
assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(YcF u hu _ _ _ _ Live Lr Wide(Yq r)88 S)as(B1&B2&B3).
apply(Keep(Yq r)88 a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64(Yq r)88 KeyOwn S)as Ap;unfold YU in*;lia.
+refine(proj2 Gr q r Iq Ir' _(Yq r)88 c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
split;[split;[exact(YhTC u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiQG u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiQi reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhSU fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF)SepF P).
Qed.
Theorem YiQl(reserve:word 64->N->Prop)input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x(Yh guestFn_idx_start_account)u ->FLOOKUP(globals u)Ybt=Some(ValWord buf) ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 u bs X ->YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->aligned 3 buf ->YbG u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YqM reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->YjC u bs tx buf arr ->(YQW u fin tx/\account_snapshot u fin bs tx) /\YjC fin bs tx buf arr/\(forall a,YA tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rf as(InputF&SpanF&SepF&FloorF&_).
assert(Initial:YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X u dir packet) /\ Yyd u dir buf tx reserve/\YsU u bs/\Y8(memory u)tx 40=Y8(memory u)tx 40/\YrB u u)by exact(conj Input(conj Span(conj Apart(conj eq_refl(YDA u u eq_refl))))).
destruct(YiQc reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)as(MarkStep&Y' &_&_&_& (_&_&_&_&Origin)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToScan At)))as Cu.
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(hc=hu)by(unfold Yn in Pc,H;rewrite H in Pc;now injection Pc);subst hc.
assert(Rd:forall r,List.In r(os++fs) ->Ybj u hu r)by(intros r Ir;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl Ir))))).
assert(Eo:old=os).
{ apply(Ytw u hu hu bs _ old os B Bl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(Ytw u hu hu tx _ fresh fs T Tl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct(Ybo u bs _ _ YaJ Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q(os++fs))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(Q72:Yq q=Y8(memory u)bs 72).
{ destruct Slot72 as(_&G72);change(Yj u bs 72=Word(Yq q))in G72;change(Yq q=theWord(Yj u bs 72));rewrite G72;reflexivity. }
assert(PreOwn:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold Ybz;right;right;right;right;right;split;reflexivity).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(InAll:forall r,List.In r(os++fs) ->List.In r((os++fs)++ws))by(intros r Ir;apply List.in_or_app;now left).
assert(Above:forall r b len,List.In r(os++fs) ->YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hu/\24<=len).
{ intros r b len Ir S;destruct(Rd r Ir)as(Lr&Wr&Wide' &Live).
destruct(YcF u hu _ _ _ _ Live Lr Wide' b len S)as(B1&B2&B3).
pose proof(proj2(proj1 Gr r(InAll r Ir))_ _ b len PreOwn S)as Ap;unfold YU in Ap;change(w2n(n2w 88:word 64))with 88 in Ap;lia. }
set(K:=scan_kept u bs tx(os++fs)).
assert(LoB:lo<=w2n bs)by exact L.
assert(KBd:forall h b len,Yn u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh Kb;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in LoB;change(w2n YG)with 2701132496 in LoB.
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[lia|lia|destruct(Above r b len Ir S);unfold lo;lia]. }
assert(KBf:forall b len,K b len ->YU b len buf 64).
{ intros b len[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];unfold YU;[lia|lia|].
pose proof(proj2(proj1 Gr r(InAll r Ir))buf 64 b len BufOwn S)as Ap;unfold YU in Ap;lia. }
assert(K72:forall h r,Yn u h ->Ybj u h r ->Yj u bs 72=Word(Yq r) ->Yau K r).
{ intros h r Hh R Gr72;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=q).
{ apply(Ya8 u hu hu r q R(Rd q Iq));rewrite Q72;change(Yq r=theWord(Yj u bs 72));rewrite Gr72;reflexivity. }
subst r;intros b len c w Kb Sc;destruct(Above q c w Iq Sc)as(Cq&_).
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&N72&_&S)]].
- unfold YU;lia.
- exact(proj2(proj1 Gr q(InAll q Iq))tx 72 c w TxOwn Sc).
- refine(proj2 Gr q r(InAll q Iq)(InAll r Ir)_ b len c w S Sc);rewrite Q72;intros E;apply N72;now rewrite E. }
assert(KAI:forall h r,Yn u h ->YaC u h r ->FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq r)) ->Yau(Yu5 K buf)r).
{ intros h r Hh R N;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=ai).
{ apply(Ya8 u hu hu r ai(YaQ u hu r R)(YaQ u hu ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;intros b len c w[Kb|Bf]Sc;[|exact(BufAI b len c w Bf Sc)].
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]].
- pose proof(ApartAI(n2w 88)(w2n bs+80-88)c w(or_introl(conj eq_refl eq_refl))Sc)as Ap;unfold YU in Ap|-*;change(w2n(n2w 88:word 64))with 88 in Ap;unfold lo in LoB;change(w2n YG)with 2701132496 in LoB;lia.
- exact(ApartAI tx 72 c w(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
- exact(ApartAI b len c w(or_intror(or_intror(ex_intro _ r(conj Ir S))))Sc). }
pose proof(YiQh reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(YhV(Yh guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top&Pt&GrowT).
assert(Grows:forall h',Yn fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yn in P';rewrite Pt in P';injection P' as<-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(w2n_lt fence).
split;[split;[exact(YhTC u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiQG u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiQi reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhSU fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF)SepF Prot).
Qed.
End Qda.
Module QcTb.
Import Qoq.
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
Import Qbk QZ QMW Qbh QZA QN Qau QaT Qcy Qda Qlr Qa7 QaL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiQm {F}(t before:state 64 F)bs tx h os:memaddrs before=memaddrs t ->be before=be t ->List.Forall2(YaU t bs)(block_rows++[YaJ])os -> (forall i,i<=48 \/i=72 ->Yj before bs i=Yj t bs i) -> (forall q,List.In q os ->Ybj t h q/\Ycd(YV q)t before) ->account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep.
split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slots;[exact Name|left;cbn[block_rows List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate]|].
destruct(YAg _ _ _ Bl spec(in_or_app _ _ _(or_introl J)))as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
destruct(Keep q I)as(Q&Same).
assert(q=r).
{ refine(YGU origin t hp h r q(YaQ origin hp r R)Q(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Same b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(YAg _ _ _ Bl YaJ ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yj t bs 72=panSem.Word(Yq q))in Field.
rewrite Slots,Field in Name by lia;injection Name as Addr.
destruct(Keep q I)as(Q&Same).
assert(r=q).
{ refine(YGU t before h hp q r Q R(eq_sym Addr)_).
intros a C;exact(Same _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;refine(Prev hp q _ Field b len Seg Early).
destruct R as(Base&Width&Stride&Contents).
split;[exact Base|split;[exact Width|split;[exact Stride|]]].
refine(Yl6 before t hp hp _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl(eq_sym Dom)(eq_sym Byte)_).
intros p k a Piece C;exact(eq_sym(Same p k a Piece C)).
Qed.
Lemma Y5w {F}(t before:state 64 F)bs tx h os:memaddrs before=memaddrs t ->be before=be t ->List.Forall2(YaU t bs)(block_rows++[YaJ])os -> (forall i,i<=72 ->Yj before bs i=Yj t bs i) -> (forall q,List.In q os ->Ybj t h q/\Ycd(YV q)t before) ->account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep;exact(YiQm t before bs tx h os Dom Byte Bl(fun i J=>Slots i ltac:(lia))Keep).
Qed.
End QcTb.
Module QOR.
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
Import QZ6 QbVe QbVd QoD Qat QvH FrameIterationWork Qa5 Qbr QaR QaI QJ Qab QcTT QhE Qb5k QN Qay Qae.
Import QcTb Qda QaQ Qbi Qaa QZ Qau Qar QaC QhH QbC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Y9S {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:YZ s bs tx msg fence first owns -> (forall b k,YS bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->memaddrs t=memaddrs s ->be t=be s -> (forall top a,Yn s top ->w2n bs<=w2n a ->w2n a+8<=w2n top ->YQy bs a ->YgJF bs log a ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&_&_&Gr&_)Sub Dom Byte W.
change(w2n hp<=scratchStart)in Max.
refine(YiQm s t bs tx hp os Dom Byte Bl _ _).
- intros i J;unfold Yj;apply(W hp _ H);unfold YQy,YgJF;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros q I.
destruct(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(Q&Clear).
split;[exact Q|];intros b k a Seg Cell.
destruct Q as(Lo&_&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Lo Wide b k Seg)as(B&Size&End).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(Key:owns(YD bs)64).
{ apply Sub;left;exact(active_key_region bs pl rows n bo arr tx log builder). }
pose proof(Clear _ _ b k Pre Seg)as Low.
pose proof(Clear _ _ b k Key Seg)as Away.
unfold YA in Cell;unfold YU in Low,Away.
change(w2n(n2w 88:word 64))with 88 in Low.
apply(W hp _ H);unfold YQy,YgJF;lia.
Qed.
Lemma Y3u {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:YZ s bs tx msg fence first owns -> (forall b k,YS bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=scratchStart ->YQy bs a ->YgJF bs log a ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros Rt Sub Dom Byte W.
refine(Y9S s t bs pl rows n bo arr tx log builder msg fence first owns Rt Sub Dom Byte _).
destruct Rt as(hp&os&fs&ws&H&A&Max&_).
intros top a P Low End;unfold Yn in H,P;rewrite H in P;injection P as<-.
change(w2n hp<=scratchStart)in Max;apply W;lia.
Qed.
End QOR.
Module Qtk.
Import QFh QOR Qda Qkf Qau Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZY Qbmx QLm Qat QT Qbd QJ Qab QfL Qud QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cells.
Context(tag:Ygv)(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pin:=(fun x:S=>Ydh tag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiQn(x y:S)hp:Pin x ->Yn x hp ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Qda.account_snapshot x y bs tx.
Proof.
intros(_&item&address&inner& (Placed&Cache) &_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_)H Dom B Keep.
destruct(Ylq x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
refine(Y9S x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros h a Ph Low End _ _;unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-;apply Keep;lia.
Qed.
Lemma Y3W(x y:S):Pin x ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Qda.account_snapshot x y bs tx.
Proof.
intros(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_)Dom B Keep.
refine(Y3u x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros a _ End _ _;exact(Keep a End).
Qed.
Lemma YiQo(x y:S):Pin x ->refund_path x y ->Qda.account_snapshot x y bs tx.
Proof.
intros Seed Path.
assert(E:memaddrs y=memaddrs x/\be y=be x).
{ clear Seed;induction Path as[u v(_&D&B&_)|stmt u v ev rec fuel r Check M Fr St Run Flow|stmt u v r Run Keys Low|u v w A IH C J].
- exact(conj D B).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);auto.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);auto.
- exact(conj(eq_trans(proj1 J)(proj1 IH))(eq_trans(proj2 J)(proj2 IH))). }
exact(Y3W x y Seed(proj1 E)(proj2 E)(Ygwc x y Path)).
Qed.
End Cells.
End Qtk.
Module QcTc.
Import Qtk Qda.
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
Import Qbgj QbjB Qb3 QbjE QFt QbVa Qat QZ QT QU Qcw Qaa Qao QbAd QaG QaE QQ QxQ QJ QEP QN Qbs Qcu Qad QlU Qkf Qau.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiQp(x y:T)bs pl rows n bo arr tx log buf msg fence first ws kb X hp stop:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->table_heap_frame x y hp stop -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT F Keys(R&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Saved).
pose proof F as[H T0 Al Span _ _ D B W].
split;[exact(YtW x y bs tx msg fence first X hp stop R F)|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- exact(YgJB x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop Placed Prefix H T0 Al Span Keys D B W).
- refine(Yxr x y hp stop bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yrz tx cacheTag)L Rows F _ BL LT).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
Qed.
Definition YiQq(en:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:=forall x y rv hp len key,reached Qcw.finish_body en(Yh guestFn_set_code)x ->table_heap_frame en x hp(Yac hp(len+n2w 8)%w) ->mapped x ->YE x child ->FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->Yj x child 160=panSem.Word(n2w 0) ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yj x message 32=panSem.Word key -> (w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->Ycc en x bs tx msg fence first ->Yaw x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists ws1 kb1,Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot x y bs tx.
Lemma YiQr(en mid:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->YE en child ->YH child ->Yaw en ->returned_deposit en en mid child message ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->YiQq en child message bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists ws1 kb1,Ydh cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx.
Proof.
intros BL LT M A Fr Links Ret Seed Publish.
pose proof(proj1 Seed)as R.
pose proof R as(hp&os&fs&warm&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(YgpP en en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZq en c x child _ _ Fr Fee Heap)as Step.
destruct(YgpL en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YE x child)by(unfold YE;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia. }
assert(Pass:Ycc en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y8u en x bs tx msg fence first _ _ Q Q(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yo child i)in Eq by lia;lia. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiQp en x bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass(Yut en x bs tx msg fence first X _ _ R Step Links)Body Sx)as(ws1&kb1&Sy&Sxy).
exists ws1,kb1;split.
2:{ refine(Ycg en x mid bs tx _(Ycg x y mid bs tx Sxy(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X y mid Sy D B(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
destruct Step as[Ptr P Alx Span Bs Ts Dx Bx W0].
exact(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X en x _ Seed Ptr Dx Bx(fun a _=>W0 a)). }
refine(Yvv cacheTag y mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X BL LT _ Sy).
exact(conj(f_equal snd MG)(conj D(conj B(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
Qed.
End TrackCache.
End QcTc.
Module Qpv.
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
Import QaC QcC Qbl2 Qyx QFh Qat QvH QaE Qm4 QlE Qey Qog QSs Qbi QaQ QN Qar Qae Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi evaluate.
Import ListNotations.
Lemma YiQs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:w2n h<=w2n top ->YgV s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->YgV t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns.
Proof.
intros Grow(H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_) (Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_) (h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yn in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Ywf s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Ywf s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Ywf s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len I;specialize(Bounds' b len I);lia. }
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.
Lemma YJu(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem(RT&item&address&items& (Placed&Cache) &Gaps&Loc&High&Rows&Sep).
destruct(Ylq x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&Apart).
pose proof(Yde x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
assert(Post:YgV z bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ refine(YrP x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Lay T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split;[exact(YiQs x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm X(proj1 Span)Lay Post RT)|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Yde x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(YiR x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(YlB x hp ws item Base Ready b len R)as(_&_&End).
unfold YA in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtS x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;exact(conj Post Apart).
- pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YgsY x z bs pl rows n bo arr tx first log _ address builder msg fence first(Yrz tx cacheTag)hp old fresh warm items Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;try solve[unfold YA in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(YcF x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YA in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End TrackCache.
End Qpv.
Module QRX.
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
Import QbNE QhU Qmq QcC Qjn Qhb QbUR Qyx QbcI QcQ QZ QT Qag QU QP7 Qan QaF Qah QQ QbO Qt5 Qod QY6 Qac Qai Qog Qaf QJ Qb0 QnN QY QQ6 QaL QaQ QQX QN Qar QG Qae QyJ QdV QcR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiQt input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya5 start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\Yfm s bs key \/Yfr s tx 8 20 key/\Yfr s bs 72 20 key) ->Ya s(strlit "addr")key ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych s ws bs ->Ych t ws bs/\YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l&r&Min&tab&_&_&_&_&Slot&Below&_).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QZ.Yj in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
assert(W:YHt(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Origin after_block_read en(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(Y4o en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf3f en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfum ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:Yam t bs pl rows n bo arr tx log builder msg fence first/\ YZ t bs tx msg fence first O/\frozen O ws s t).
{ destruct Mode as[(Kp&Kb)|(Kp&Kb)].
- exact(Yful ws(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen(Yh guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YP5 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgHS s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(YiR s t hp stop ws item C Grow _ Dom B _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtS s hp item Ready b len Seg);lia.
Qed.
Theorem YiQu input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya5 start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\Yfm s bs key \/Yfr s tx 8 20 key/\Yfr s bs 72 20 key) ->Ya s(strlit "addr")key ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych s ws bs ->Ych t ws bs/\YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys.
exact(YiQt input ctxt initial k Yz sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first D(fun p u=>Y9D input ctxt initial k sys p u D Sys)Sys).
Qed.
End QRX.
Module QTr.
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
Import QjC Qbw QaD Q1w QbUS Qyx QYy Qbk4 QbcQ QFt QT QU QbjM Qaw Qan Qvk QaF QaE QQ QbO Qt5 Qod Qdc Qb9l Qac Qai QbB QJ Qb0 Qab QRX Qfn QhD QnN QY QN Qte QG QP7 QdV QcR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yri YgK panLang.Skip).
Theorem YiQv input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>Yo1 x ws item kb bs pl rows n bo arr tx log builder msg fence first/\YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG start))YaF) ->mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->Ya5 start ws -> (account_key_phase true s tx key/\ Yfm s bs key \/Yfr s tx 8 20 key/\Yfr s bs 72 20 key) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Mode Addr Run Time.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E(Pl&Rows);exact(conj(Yp8 a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl) (YcW a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yl en=Yl s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
assert(ModeE:account_key_phase true en tx key/\Yfm en bs key \/Yfr en tx 8 20 key/\Yfr en bs 72 20 key).
{ destruct Mode as[(Phase&Block)|(Phase&Block)].
- left;exact(conj(account_key_phase_frame true s en tx key E Phase)(YiP s en bs key E Block)).
- right;exact(conj(YoG s en tx 8 20 key E Phase)(YoG s en bs 72 20 key E Block)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place&Cache) &Rows).
split.
- exact(YiQt input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Origin Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key ModeE(Ad _ Addr)Cache Place).
- destruct ModeE as[(Tx&Bs)|(Tx&Bs)].
+exact(YgHX input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows).
+exact(YgYN input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YwG in Visit,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd8 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Yj6 _ _ _ _ End))).
destruct(Yq3 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YgK b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yri YgK panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place&Cache) &Rows).
pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&warm&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygpd start b u hp Map(Yab _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(Yhn b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(Ygqd b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span(YgYk b u(path_mapped _ _ _ _ Map Site)Empty)Dom By Keep). }
exact(Yxr b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc(fun k I=>YgYk b u(path_mapped _ _ _ _ Map Site)Empty k ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
Theorem YiQw input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>Yo1 x ws item kb bs pl rows n bo arr tx log builder msg fence first/\YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in let main:=Yz in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->Ya5 start ws -> (account_key_phase true s tx key/\ Yfm s bs key \/Yfr s tx 8 20 key/\Yfr s bs 72 20 key) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys.
exact(YiQv input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb D(fun p u=>Y9D input ctxt s0 k sys p u D Sys)Map Sys).
Qed.
End QTr.
Module QcTd.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCN Qgf QeB Qag Qaw Qah Qa8 QaE Qce QQ Qa9 Qdh Qaf QJ QaL QN QG Qay Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiQx input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB d ->reached YeB d body en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->w2n(YD bs)+64<=w2n log/\Yal bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) /\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)).
Proof.
intros D start Visit Path R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof R as(h&old&fresh&warm&_&_&Limit&Positive&Tlo&Fence&Msg&Bound&B&T&_).
destruct(YBH input ctxt s0 k d _ en bs tx D Visit Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) & (Fixed&CK)).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yaj _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(Yz5 start d M(Qaw.Yab _ _ _ D)Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
destruct(Qce.initialized_block_key_address input ctxt s0 k d D Visit)as(base&BG&K).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in B.
injection B as ->.
destruct initialized_tail_checked as(_&_&_&_&StableKey&Keeps&_).
pose proof(YlJ bs ltac:(lia)).
split;[exact Low|]. split;[split;lia|]. split;[rewrite(proj2(Yaj _ _ Keeps _ _ _ _ Cs StableKey Path));exact K|].
split;[lia|]. split;[exact High|].
rewrite(proj2(Yaj _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
End QcTd.
Module QcTe.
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
Import QjC QgW QUl Qbl1 QBK Qbfi Qbf8 Qyx QGC QdU QE2 Qb3 Q1d QFh QeB Qat QT QD4 QU Qan Qah Qvg QQ QbO Qt5 Qod Qac Qai QJ Qb0 Qab Qaj QcRE QTr QmM QfL Qpv QnN QY QN Qar Qdm QG QcTd QhU Qag Qa8 Qm0 QdV QcR Qj3 QiT Qaf.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem YiQy sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot YeB d ->reached YeB d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(YJ _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached YeB d p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG boot))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF Ytk YeB=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y5q input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y7F input ctxt initial k d D Root)as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiQx input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiK5 s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ intros g z val At E Arg Get.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Ycf s g _ _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycc g z bs tx msg fence first/\ (forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YXe input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(Y0W input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Ycf g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
split;[exact(Keep sel RT)|].
pose proof(YiK5 g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ Yfm g bs ca \/Yfr g tx 8 20 ca/\Yfr g bs 72 20 ca).
{ destruct(Yw7 bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(Ygl g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(YiQv input ctxt initial k lower YeB d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items ca val ws item kb D Origin Map Root(reached_trans _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(YgfV s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz).
pose proof(Ysn z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Ycf z u _ _ _ _ _ _(fun X H=>proj1(Yxq z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C StableJ Path)), <-(proj2(Yaj _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiQx input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)as(_&_&Buf&_&_&Cap).
assert(Bu:Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YJu cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
assert(ReadTx:YoB tx ca \/Yci u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
destruct(YgxJ u last bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)as(_&_&_&_&Move&_&Early).
split;[exact(Move sel RT)|].
assert(Gap:YsA log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YgsX bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)boot u last v ca inner ws item kb Map(reached_trans _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A Ku Body)as(Rend&Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhn u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End QcTe.
Module QcTf.
Import Qaz5.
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
Import QaC QZ QT QU Qaa QQ QcTb Qda Qmk QrW Qbi QaL QN Qar Qau QaT QbA Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YiQz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(access:bool)sp tab ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In sp(if access then message_access_rows else tx_rows) ->Yj s(if access then msg else tx)(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Qda.account_snapshot s t bs tx.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Sp Field M T Body.
assert(Binding:exists item,List.In item(fresh++warm) /\tab=Yq item).
{ destruct access.
- destruct(Ybo _ _ _ _ sp Warm Sp)as(pre0&item&rest0&Eq0&Sl&_).
exists item;split;[apply in_or_app;right;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0.
- destruct(Ybo _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
exists item;split;[apply in_or_app;left;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0. }
destruct Binding as(item&It& ->).
assert(In:List.In item((old++fresh)++warm))by(rewrite<-app_assoc;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\ forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->YA b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yau(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Yk7 s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End(proj1(YfH _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(Ywu s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YA,YU in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
refine(Y5w s t bs tx hp old D B Block _ _).
- intros i J;unfold Yj;apply(Owned bs 80);[left;left;left;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
assert(Ne:Yq item<>Yq r).
{ rewrite<-app_assoc in ND;exact(not_eq_sym(YeWN old(fresh++warm)r item ND Old It)). }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.
Lemma YiR0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->Yj s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->Qda.account_snapshot s t bs tx.
Proof.
exact(YiQz s t bs pl rows n bo arr tx log builder msg fence first false sp tab ret).
Qed.
End QcTf.
Module QcTg.
Import QcTf Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qez QZ QT QU QQ QgS Qab QaL Qau QaT QbA Qa0.
Open Scope N_scope.
Theorem YiR1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->Qda.account_snapshot s t bs tx.
Proof.
intros G Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t(record_offset row)name tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
refine(Yd3 s fin t bs tx Exit _).
refine(Ycg s en fin bs tx(Yd3 s s en bs tx Entry(Yji s bs tx))_).
refine(YiR0 en fin bs pl rows n bo arr tx log builder msg fence first row _ rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Member SlotE Me T _).
left;exists key,(n2w 1);auto.
Qed.
End QcTg.
Module QcTh.
Import QXd QJe Qbi QT.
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
Import Qbk QZ Qaa QMW Qab Qcv QaL QN Qar Qau QaT QCP QEd Qda QaC QxZ QcI QrW Qae Qa7 QQ QU QJ QtC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YiR2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yj s bs 72=Word(Yq r) ->YaR s hp r -> (YK8(Yq r)(array_order(table_arrays_at r))(Yc9(table_arrays_at r))key hp(Yav r) \/YJ2 hp r key) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Qda.account_snapshot s t bs tx.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&_&_&Bl&Tx&_&Group&ND&Bounds)Ptr Slot Tr Rel M T K V Run.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YAg _ _ _ Bl YaJ ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yj s bs 72=Word(Yq q))in Field.
rewrite Slot in Field;injection Field as Addr.
assert(InQ:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=q)by exact(Ya8 s hp hp r q(proj1 Tr)(proj1(proj1 Group q InQ))Addr).
subst q.
assert(Keep:forall b k a,YS bs pl rows n bo arr tx log builder fence first b k ->YA b k a ->memory t a=memory s a).
{ intros b k a Own Cell;destruct(Bounds b k Own)as(Low&Size&End).
exact(Yk7 s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End(proj1(YfH _ _)(proj2(proj1 Group r InQ))b k Own)Cell). }
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
split.
- refine(YiQG s t bs tx hp old fresh warm Bl Tx(fun item J=>proj1(proj1 Group item(in_or_app _ _ _(or_introl J))))ND Fit _).
intros b k a[(-> & ->)|[(-> & ->)|(item&J&Ne&_&Seg)]]Cell.
+apply(Keep bs 80);[left;left;left;auto|exact Cell].
+apply(Keep tx 72);[left;right;auto|exact Cell].
+change(Yq item<>theWord(Yj s bs 72))in Ne;rewrite Slot in Ne.
assert(A:List.In item((old++fresh)++warm))by(apply in_or_app;now left).
destruct(proj1(proj1 Group item A))as(Base&_&Str&Live).
destruct(YcF s hp _ _ _ _ Live Base Str b k Seg)as(Low&Size&End).
apply(Yk7 s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End);[|exact Cell].
exact(proj1(YfH _ _)(proj2 Group r item InQ A(not_eq_sym Ne))b k Seg).
- assert(Field:Yj t bs 72=Word(Yq r)).
{ rewrite<-Slot;unfold Yj;apply(Keep bs 80);[left;left;left;auto|].
unfold YA;rewrite Yo by lia;lia. }
assert(Shape:YaR t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp nodes order)).
{ destruct Rel as[Public|Resident].
- exact(YdEO s t hp r key(Word value)ret Tr Ptr Al Lim Public M T K V Run).
- exact(YeIE s t hp r key value ret Tr Ptr Al Lim Resident M T K V Run). }
destruct Shape as[Same|(ns&ord&stop&_&_&Grown)].
+exact(YiQJ s t bs tx hp hp r r(proj1 Tr)Slot(proj1 Same)Field ltac:(lia)eq_refl(or_introl eq_refl)).
+exact(YiQJ s t bs tx hp stop r(relocated_row r hp ns ord) (proj1 Tr)Slot(proj1 Grown)Field ltac:(lia)eq_refl(or_intror(N.le_refl _))).
Qed.
End QcTh.
Module QcTi.
Import QnN QXd Qa7 QaK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qez QaD QcQ QT QU Q0Z QgN QQ Qod QQb Qac QgS QjH QJ Qab QaL QN QaT.
Open Scope N_scope.
Import QcTh QcTg Qda Qt5 Qqa QcI QxZ Qau QZ Qae.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.
Lemma YiR3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:Yam s bs pl rows n bo arr tx log builder msg fence first -> (Yfm s bs key \/Yfr s bs 72 20 key) ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Qda.account_snapshot s t bs tx.
Proof.
intros Tables Phase M K Run.
assert(Ready:exists hp item,Yn s hp/\Yao s bs 72(Yq item) /\ YaR s hp item/\ (YK8(Yq item)(array_order(table_arrays_at item)) (Yc9(table_arrays_at item))key hp(Yav item) \/YJ2 hp item key)).
{ destruct Phase as[Phase|(hp&item&P&S&R&Size&Rel)].
2:{ exists hp,item;exact(conj P(conj S(conj R(or_intror Rel)))). }
destruct Phase as[((hp&item&P&S&R&Size) &Above&Fit)|(hp&item&P&S&R&Size&Rel)].
- exists hp,item;split;[exact P|split;[exact S|split;[exact R|left;right;rewrite Size;auto]]].
- exists hp,item;exact(conj P(conj S(conj R(or_introl(or_introl Rel))))). }
destruct Ready as(hp&item&Ptr&Slot&Row&Rel).
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YpK s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yq item))by(change(Yj(Yl en)bs 72=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
refine(Yd3 s fin t bs tx Exit _).
refine(Ycg s en fin bs tx(Yd3 s s en bs tx Entry(Yji s bs tx))_).
exact(YiR2 en fin bs pl rows n bo arr tx log builder msg fence first hp item key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Pe Field(YiF s en hp item Entry Row)Rel Me T Key V Body).
Qed.
Theorem YiR4 {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached root start block_lookup_tail s ->R s ->Yfm s bs key ->Ya s(strlit "addr")key -> (forall x y v,reached root start after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qda.account_snapshot x y bs tx) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Qda.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqj _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Yd3 s s t bs tx Frame(Yji s bs tx)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycr s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(ProofBatch0080.Qt5.Yf3R s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y9U mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdaB mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(Ycr marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
refine(Yd3 s done_ t bs tx Exit _).
refine(Ycg s before done_ bs tx _(Witness before done_ ret AtWitness Tb Read)).
refine(Yd3 s marked before bs tx Next _).
refine(Ycg s mark marked bs tx(Yd3 s s mark bs tx Entry(Yji s bs tx))_).
exact(YiR3 mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm(or_introl(ProofBatch0080.Qt5.Yf3R s mark bs key Entry Phase))Mm Key Write).
Qed.
Local Definition optional_tail:=YnA(Yh guestFn_get_account_optional).
Theorem YiR5 {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->R s ->account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key -> (forall x y v,reached root start after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qda.account_snapshot x y bs tx) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Qda.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yd5 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(ProofBatch0080.Qt5.Yf3S s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YED s u key Addr Mark)as Au.
pose proof(YiR1 s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark)as Su.
destruct(YyX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Yd3 s u t bs tx Same Su).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycr u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(ProofBatch0080.Qt5.Yf3S mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(ProofBatch0080.Qt5.Yf3R u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
refine(Yd3 s last t bs tx Exit _).
refine(Ycg s marked last bs tx _(YiR4 root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ(YED mark marked key AddrM MarkM)Witness Read)).
refine(Ycg s mark marked bs tx(Yd3 s u mark bs tx Entry Su)_).
exact(YiR1 mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Rm(or_introl eq_refl)Mm AddrM MarkM).
Qed.
End QcTi.
Module QS4.
Import QbcG QnN QcTg QaT QGC QdU Qgy Qae QcTi QOR Qda QaC QgS QcQ.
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
Import QjC QbUQ QbNO QT QU Qan Qah QSt QQ QbO Qt5 Qod Qb9l Qac Qai QJ QY Qbi QaL QQX QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Y3n input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall key,(account_key_phase true s tx key/\Yfm s bs key \/Yfr s tx 8 20 key/\Yfr s bs 72 20 key) ->Ya s(strlit "addr")key ->Qda.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Key Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(All:R t/\Qda.account_snapshot s t bs tx).
2:{ exact(proj2 All). }
refine(YNH input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>R u/\Qda.account_snapshot s u bs tx)D Visit(reached_root _ _)(conj RM(Yji s bs tx))_ _ _ _ Run).
- intros u v E(A&B);exact(conj(Ycr u v _ _ _ _ _ _ _ _ _ _ _ _ E A) (Yd3 s u v bs tx E B)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A&Snap)Fr.
split;[exact(YJl u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|].
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Ycg s u v bs tx Snap(Y9S u v bs pl rows n bo arr tx log builder msg fence first owns A(fun _ _ W=>W)Dom Byte _)).
intros top addr Ptr _ End _ _;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr End).
- intros en last v At Fr Ad(A&Snap)Opt.
assert(Witness:forall x y rv,reached(Yh guestFn_get_account)s after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y/\Qda.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YW9 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(Y9S x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr Low End). }
destruct Key as[(Kp&Kb)|Resident].
2:{ refine(YgYB bs pl rows n bo arr tx log builder msg fence first _ s Ms(fun z=>Qda.account_snapshot s z bs tx)_ _ _ _ en last key v At A(YoG s en tx 8 20 key Fr(proj1 Resident)) (YoG s en bs 72 20 key Fr(proj2 Resident)) (Ad key Ka)Opt Snap).
- intros x y _ E Old;exact(Yd3 s x y bs tx E Old).
- intros x y addr Rx _ Mx _ Bind Write Old.
exact(Ycg s x y bs tx Old(YiR1 x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
- intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Ycg s x y bs tx Old(YiR3 x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
- intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry&Sxy).
exact(conj Ry(Ycg s x y bs tx Old Sxy)). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(YiP s en bs key Fr Kb)as Block.
split.
+exact(Yf3U _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka) (fun x y rv W Q E=>proj1(Witness x y rv W Q E))Opt).
+exact(Ycg s en last bs tx Snap(YiR5 _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka) (fun x y rv W Q E=>proj2(Witness x y rv W Q E))Opt)).
Qed.
Theorem YiR6 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->forall key,Ycv bs tx msg fence first s key ->Ya s(strlit "addr")key ->Qda.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge Ix key Key Ka.
refine(Y3n input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge(proj1 Ix)key _ Ka).
destruct(Yw7 bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident];[left|now right].
assert(Mode:Yec s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(YpH s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
exact(Ygl s bs tx key(proj2(proj2 Ix))Mode).
Qed.
End QS4.
Module QcTj.
Import Qtk Qda QcTi.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import ListNotations.
Import QaC Qbca Qbcf Qbcd Qbcg Qbch Qbnc Qyx Qb3 Qbcl QeY Qbcp Qbck QFh Qb9o Qat QT QU QP7 Qan Qah QaE Qgy Qtj QQ QbO Qac Qai QJ Qb0 QgS Qab QmM QfL Qpv QnN QY QN QqV QG Qae QdV QcR.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem YiR7 sel ws kb main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG start))YaF) ->reached QG.entry_call start main sys ->reached main sys deploy_checks s ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfr s bs 72 20 key ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D start builder Origin Sys Visit Work Before After U P Run Low Sp Floor Sponge Key Bk Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[|exact(Yd3 s s t bs tx Eq(Yji s bs tx))]. exact(pinned_frame cacheTag s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Seed). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycr s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf3i x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoG s x bs 72 20 key Ex Bk)as Bx.
pose proof(YgZ2 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(YfE s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Origin _ a(reached_trans _ _ _ _ _ _ Visit Ra))Nib)as Now.
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxK ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YxK;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&warm2&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(pinned_frame cacheTag s x bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Ex Seed)as(RT&item&address&items& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
destruct(Ylq x ws bs item(proj1 Prefix)Placed)as(LowWs&Top).
assert(Mid:Ydh cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ split.
- set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/sel b len).
pose proof(YiM x bs tx msg fence first O sel R RT)as Joined.
destruct(YgYy x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y&_).
exact(Yet y bs tx msg fence first sel Both Y(fun _ _ I=>or_intror I)).
- exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros cell A;apply(Ygxz ws x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark LowWs Top cell);lia.
+exact(YgZ1 x y key r bs pl rows n bo arr tx log builder msg fence first ws item kb Mx R Bx Kx Mark Prefix).
+exact(YgZ5 x y key r bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address(Yrz tx cacheTag)items Mx R Bx Kx Mark Before After Rows). }
destruct(YgZJ input ctxt s0 k a b lower ws hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Front Now Below Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct Out as[H0 H1 Al0 Span Keys Dom Byte Keep _].
split.
2:{ pose proof(Ycg s x y bs tx(Yd3 s s x bs tx Ex(Yji s bs tx)) (YiR3 x y bs pl rows n bo arr tx log builder msg fence first key r R(or_intror Bx)Mx Kx Mark))as Sy.
exact(Yd3 s b t bs tx Et(Ycg s a b bs tx(Yd3 s y a bs tx Ea Sy) (YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel a b hp(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)H0 Dom Byte Keep))). }
apply(pinned_frame cacheTag b t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Et).
refine(YJu cacheTag a b hp stop bs pl rows n bo arr tx log buf msg fence first ws kb sel H0 H1 Al0 Span Dom Byte _ Before After Keep(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)).
intros name N;apply Keys;unfold YgZA;cbn[List.map List.In]in N|-*;tauto.
Qed.
End TrackCache.
End QcTj.
Module QBc.
Import Qda Qtk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkO QeR Qbf QxH Qat QBu QfK QT Qpa Qa2 QU Q7s Qao QaM QaH Qcd Q6L QaE QV6 QDV Qbm QpX QbO3 Qkt Qtp QAF QQ Qus Qi0 Qac Q5f Qaq QbD Qaj Q6w QcRJ QcRL QcOP QfL Qud Qpv QlN QfU QN SiteTracker QKH Qae Qak Qaz Qad.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiR8:forallb(fun k=>forallb(preserves_key k 7)Y5c)Yro=true.
Proof. vm_compute;reflexivity. Qed.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(Ys9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Bundle:=(fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Definition Yr5(x:S):=Live x/\Bundle x/\account_snapshot a x bs tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YiR9(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x -> (forall q,(forall i,List.In i(184::Ykb) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->Yr5 x ->qbb o ev rec z ->Yr5 z.
Proof.
intros Fr Gap G D B Keep(L&Ix&Snap)Iz.
split;[exact(YiKC a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
split.
2:{ refine(Ycg a x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Ix D B _)).
intros q H;apply Keep;intros i I;apply YqX;[exact Fr|cbn[Ykb List.In]in I;intuition lia|lia]. }
refine(Yvv cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(conj G(conj D(conj B _)))Ix).
intros q H;apply Keep;intros i I;apply YqX;[exact Fr|cbn[Ykb List.In]in I;intuition lia|lia].
Qed.
Lemma YiRA(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Yr5 x ->Yr5 z.
Proof.
intros Fr Gap E D B L.
exact(YiR9 x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Yp9 o x z ev rec E(proj1(proj1 L)))).
Qed.
Lemma YiRB(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->Ywc[64;72;184]dst val=true ->Yr5 x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaZ r ->Yr5 z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(YfxG x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiR9 x z Fe Gap(proj2(Ybl _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbS _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Ykb]in In|-*;tauto.
Qed.
Lemma YiRC(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yr5 x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->Yr5 z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfxF x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEe HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YA0 _(YnQ 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qaz.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbM _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9k entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiR9 x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Ykb List.In]in I|-*;tauto.
Qed.
Lemma YiRD root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev -> (f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YN site f args ->YcQ root h Yr5 site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Ykb) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Ykb List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YfxE root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiR9 x z Fr Gap(YfXM c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHw c z ev _ YbO0 r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfx0 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YfXL Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiR9 x z Fr Gap(YfXN c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHw c z ev _[strlit "min"]r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
Lemma YiRE root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcP f=true ->YN site f args ->YcQ root h Yr5 site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At(L&BundleX&Snap)Enter Run Flow.
split;[exact(YiKH a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(YEu root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof BundleX as((hp&_&_&_&Ptr&Al&Max&_) &_).
assert(Pt:Yn z hp).
{ unfold Yn;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact Ptr. }
split.
2:{ refine(Ycg a x z bs tx Snap(YiQn cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z hp BundleX Ptr D B _)).
intros q _ End;apply Low;change(w2n Yy)with scratchStart in Max;lia. }
refine(YJu cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al(conj(N.le_refl _)Max)D B _ Before After _ BundleX).
- intros key I.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&_&Found&_);rewrite(proj1 Mx)in Found.
exact(YbL key 7 f((proj1(forallb_forall _ _))((proj1(forallb_forall _ _))YiR8 key I)f(YCi f Check))vs p ls rt Found(set_locals ls(dec_clock x))z r(proj1 Mx)Run).
- intros q _ End;apply Low;change(w2n Yy)with scratchStart in Max;lia.
Qed.
Lemma YiRF(s t:S)stmt r writers:Yjs YLU(YGn writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yr5 s -> (forall site f args,writers f=true ->YN site f args ->YhQ stmt s Yr5 site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yr5 t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YiRA x z Fe Gap)as T.
refine(YET stmt s Yr5(fun p=>YLU p||arithmetic_read_only(arithmetic_reader 5)p) (YFM(YGn writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(YdA _(Yb2 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YLU in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfXD in Rc;subst q.
exact(YiRC x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiRB x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Yt8;exact(reader_invocation stmt s Yr5 f Ar T M site args Here). }
unfold YGn in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Yt8.
exact(YiRE stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yt8;exact(reader_invocation stmt s Yr5 _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Yt8.
exact(YiRD stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Yt8.
exact(YiRD stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End TrackCache.
End QBc.
Module QcTk.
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
Import QaC QbcG QcQ QT QU Qan Qah QSt QQ QbO Qt5 Qod Qac Qai QJ QOR QcTi QcTg Qda QnN QY QaL QQX QN QG QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiRG input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall key,(account_key_phase true s tx key/\ Yfm s bs key \/Yfr s tx 8 20 key/\Yfr s bs 72 20 key) ->Ya s(strlit "addr")key ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ Qda.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Mode Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Witness:forall x y rv,reached(Yh guestFn_get_account_optional)s after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y/\Qda.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YW9 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(Y9S x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr Low End). }
destruct Mode as[(Phase&Block)|(Tx&Bl)].
- split.
+exact(Yf3U _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj1(Witness x y rv W Q E))Run).
+exact(YiR5 _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj2(Witness x y rv W Q E))Run).
- refine(YgYB bs pl rows n bo arr tx log builder msg fence first _ s Ms(fun z=>Qda.account_snapshot s z bs tx)_ _ _ _ s t key ret(reached_root _ _)RM Tx Bl Ka Run(Yji s bs tx)).
+intros x y _ E Old;exact(Yd3 s x y bs tx E Old).
+intros x y addr Rx _ Mx _ Bind Write Old.
exact(Ycg s x y bs tx Old(YiR1 x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
+intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Ycg s x y bs tx Old(YiR3 x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
+intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry&Sxy).
exact(conj Ry(Ycg s x y bs tx Old Sxy)).
Qed.
End QcTk.
Module QcTl.
Import Qda QS4 QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbw Q9p QY8 QGC QbgH QdU Qat QT QkL Q7s QcMb Qoo Qan QaF QbL Qao Qbp QaG Qah QaE Qgy Qbm QsJ QQ Qa9 Qt5 Qod Qac QyU Qai Qaq QJ Qb0 QcOQ QBc Q6w QTr QcPS QmM QfU QnN QY QN SiteTracker QG Qak.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiRH sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YE h ev ->empty_word h ->Yd2 h bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->YN site(strlit "get_account")args ->YhQ(before_mark gc_m1 YbT)h(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(L&Seed&Snap)Enter Body Fl.
split;[exact(YiJy input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&_).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi85 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YsY a u h x z gc_m1 YbT site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiT x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymg bs tx msg fence first h c addr(Yvk h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(YQ guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr/\ Yfm c bs addr \/Yfr c tx 8 20 addr/\Yfr c bs 72 20 addr).
{ destruct(Yw7 bs tx msg fence first c addr Kc(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Ygl c bs tx addr(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YpH c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left]. }
destruct(YiQw input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items addr rv ws item kb Decl M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Lz)as(Post&Next).
split.
2:{ exact(Ycg a x z bs tx Snap(Ycg x c z bs tx(Yd3 x x c bs tx eq_refl(Yji x bs tx)) (Y3n input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor(proj1 Ic)addr Mode Addr))). }
split.
+exact(proj1(YiFW sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(Yw7 bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YiRI sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->evaluate(before_mark gc_m1 YbT,h)=(r,t) ->YaZ r ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiRF cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r Y0V(proj1 YiCk)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold Y0V in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YiRH sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End QcTl.
Module QcTm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdU Qcz QuH QjN QBu QkL Q7s Qan QaF Qao Qbp QaE QaU QDn Qbm QaN QQ Qa9 Qac Qai Qaq QJ Qb0 Qab Qaj QcOQ QBc QcTl QcOP QfU QN QG QTF.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation Live:=(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Lemma creation_registered_stage(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaZ v ->Live y) ->Yjs YLU(YGn arm)yes=true -> (forall u,reached YbT en yes u ->forall site f args,arm f=true ->YN site f args ->YhQ yes u Live site f args) ->reached YbT en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached YbT en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached YbT en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YEy _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YiRA cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaZ v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiRF cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiRA cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
Lemma YiRJ sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in P t \/exists m last,reached YbT h Yhq m/\P m/\evaluate(Yhq,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ h t r(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiCk))_(reached_root _ _)Run Flow).
- intros y v;exact(YiRI cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.
Lemma YiRK sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcD bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yal bs tx ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h -> (forall m,reached YbT h Yhq m ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->forall site f args,YPa f=true ->YN site f args ->YhQ(before_mark gc_m2 Yhq)m(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site f args) -> (forall x,reached YbT h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhQ gc_col x(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in P t \/exists m last,reached YbT h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(YiRJ sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiCk as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Yhq,m)=(v,y) ->YaZ v ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel y).
{ intros y v;exact(YiRF cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m y _ v YPa K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ m last r YRb M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YRb in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YiRA cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End TrackCache.
End QcTm.
Module QcTn.
Import Qda QcTf QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import QaC Qbw QVL QgW Qyx Qb3 QbNr QFh Qat QZ QT QU QkL QcLl QcLk Q74 Qla Qao Qbp QaE Qgy Qtj QsJ QQ Qha QYh Qbn Qkz Qaq Qab QbhM QBc QcRI QcRH QmM QfL QfU QjZ QN Qar Qau SiteTracker QaT Qae QcI.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiRL sel ws kb(s t:S)ev bs pl rows n bo arr tx log buf msg fence first ca:let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Yj s msg 152 ->Ykv s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yuy,s)=(None,t) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros builder Before After M Fr Ev Link Tr K Created I Run Seed.
pose proof(proj1(creation_warm_packet sel s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run))as Pass.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4c s t ev(Yq r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(YfE s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yq r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(Yid s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi4a en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
pose proof(pinned_frame cacheTag s en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Entry Seed)as(_&item&address&inner& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
split.
2:{ refine(Yd3 s fin t bs tx Exit(Ycg s en fin bs tx(Yd3 s s en bs tx Entry(Yji s bs tx))_)).
exact(YiQz en fin bs pl rows n bo arr tx log builder msg fence first true(Build_record_table 152 20 24 4) (Yq r)rv Rm(or_introl eq_refl)SlotE Me Tab(or_introl(ex_intro _ ca(ex_intro _(n2w 1)(conj Key(conj V SetCall)))))). }
apply(pinned_frame cacheTag fin t bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Exit).
split.
- exact(YhI t fin _ _ _ _ _ sel(eq_sym Exit)(proj1(Pass sel(proj1 Seed)))).
- exists item,address,inner;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+destruct(Ylq en ws bs item(proj1 Prefix)Placed)as(Low&Top).
destruct(Yi4b en fin bs tx msg fence first r hp ca(n2w 1)rv(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Me Rm(or_introl SlotE)Re H Query Tab Key V SetCall)as(_&Keep&_).
apply(Yhn en fin ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Bound End;apply(Keep(n2w 88)(w2n bs+80-88)q ltac:(left;left;do 5 right;auto));unfold Qar.YA;change(w2n(n2w 88:word 64))with 88;lia.
+exact(YglW en fin ws item kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp ca(n2w 1)rv Prefix(or_introl eq_refl)SlotE Re H Al Lim Query Me Tab Key V SetCall).
+exact(YfwF en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)inner r hp ca(n2w 1)rv Me After Rows(or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall).
Qed.
Lemma YiRM sel ws kb(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yj s ev 168=Yj s msg 152 ->Ykv s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->YN site(strlit "warm_address")args ->YhQ(before_mark gc_m2 Yhq)s(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route(L&Seed&Snap)Enter Body Fl.
split;[exact(YiKB a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QVL.YoW).
{ change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeNl _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y4D(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKA s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(YiRL sel ws kb s t ev bs pl rows n bo arr tx log buf msg fence first ca Before After M Fr Ev Link Tr K Created Idx Run Seed)as(Pin&Step).
exact(conj(pinned_frame cacheTag t z bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(eq_sym Exit)Pin) (Yd3 a t z bs tx(eq_sym Exit)(Ycg a s t bs tx Snap Step))).
Qed.
End TrackCache.
End QcTn.
Module QmG.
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
Import QZY QBG QPE Qyx QYy QFt Qat QT Qvk Qao QaE Qbd QJ Qab QN Qau SiteTracker Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Definition Yya(x:state 64 F):=YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ Yo1 x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Abbreviation Step:=Yya.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Y49(x y:state 64 F):YlP x y ->Step x ->Step y.
Proof.
intros(G&D&B&W) (Rows&Place&Cache).
split.
- pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+intros;now rewrite G.
- split.
2:refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);intros;now rewrite G.
refine(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply W;lia.
Qed.
Lemma YI1(x y:state 64 F):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq;apply Y49;apply(Yfe1 x x y Eq);repeat split;intros;reflexivity.
Qed.
End Layout.
End QmG.
Module QcTo.
Import QcTk Qda QOR QaC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw Qbf QVL QgW Qb3 QbcQ Qat QT QU QkL Q7s QcLm QcMd QcLl Q74 Qoo Qla Qan QaF Qao Qbp Qah QaE Qgy QaU Qtj QsJ QQ QbO Qac Qai Qkz Qaq QJ Qb0 Qab QcRO QcRG QBc QcTm QcTn QmG QRX QmM QfU QjZ QY QN QkG SiteTracker QG.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem created_alive_rows_placed input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YlT x bs tx msg fence first target(Ycf en x _ _ _ _ _ _(Ya3 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
destruct(YiRG input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_intror(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgYN input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiQu input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P B ltac:(lia)Layout Sponge target(or_intror(conj Kp Kb))eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Ycg en x _ bs tx(Yd3 en en x bs tx eq_refl(Yji en bs tx))_).
refine(Ycg x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(Yd3 y last st bs tx eq_refl _)end.
refine(Y3u y _ bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(Y49 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Lemma YiRN sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "is_account_alive")args ->YhQ(before_mark gc_m2 Yhq)s(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(YiKN input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Ygf _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf w en bs tx msg fence first ca(Ya3 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiK9(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yrz tx cacheTag)ca ws item items D Site Rp U P Lz Floor Before After Work Index Addr Cx(conj Rows Place)Body)as((Next&Post) &Step).
split;[|exact(Ycg a w z bs tx Snap(Ycg w en z bs tx(Yd3 w w en bs tx eq_refl(Yji w bs tx))Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YiRO sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y73 h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h -> (forall m,reached YbT h Yhq m ->Yi8B m ev bs tx msg fence first ca ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->forall site args,YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)m(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args) -> (forall x,reached YbT h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhQ gc_col x(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in P t \/exists m last,reached YbT h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(YiRK cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8C input ctxt s0 k lower a u h m ev bs tx msg fence first D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YPa in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(YiRM cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args Before After Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YiRN sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End TrackCache.
End QcTo.
Module QcTp.
Import QS4 Qtk Qda.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbw QbcE QbaH QVL QgW Qbca Qb3 Qat QT QU QkL QcLv QcM2 QcLm QcMd QcLl Q74 Qla Qan Qcq QaF Qao QSf Qbp QaG Qah QaE Qgy QaU Qtj QsJ QQ QbO Qa9 QfH Qac Qai Qbn Qkz Qaf Qaq QJ Qb0 Qab QcTj QcRP QcRS QBc QcTo QTr QcPS QmM QfL Qbv QfU Qfn QnN QjZ QY QN QkG SiteTracker QG.
Import QdV QcR QP7.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qda.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycf en e bs tx msg fence first target(Ya3 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi5r input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(YfE mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Ycf e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YWf mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YMm e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(YfE en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YlT e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(YiQv input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)items target value ws item kb D Origin Map Sys(reached_trans _ _ _ _ _ _ Sub ReadSite)U P(conj Place Rows)Before After Sponge Work(or_intror(conj Tx Bl))eq_refl Get ltac:(lia))as(Placed&Next).
pose proof(YiFW sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
assert(Px:Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiR7 cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Sys(reached_trans _ _ _ _ _ _ Sub Post)Work Before After U P Tail ltac:(lia)Sx Floor Sponge Key(YoG mid x _ _ _ _ eq_refl Bk)Ixx Px)as(Last&Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(Y3n input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge(proj1 Ie)target(or_intror(conj Tx Bl))eq_refl)as Read.
exact(Yd3 en last z bs tx Frame(Ycg en x last bs tx(Yd3 en mid x bs tx eq_refl(Ycg en e mid bs tx(Yd3 en en e bs tx eq_refl(Yji en bs tx))Read))Snap)). }
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Theorem YiRP sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ydh cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
exact(proj1(deploy_snapshot sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed)).
Qed.
Lemma YiRQ sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi8B s ev bs tx msg fence first ca ->YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)s(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(YiKT input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgXz,YgY3 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y9u s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YE w ev).
{ destruct(Yi4c s w ev(Y8(memory s)ev 168)ca M K0 Ev(conj(Ycm s ev 168 M Fr ltac:(lia)eq_refl)(Ybs s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YE;rewrite(f_equal globals Exit:globals w=globals endw), (YYd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKP input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5J ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKQ q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf x en bs tx msg fence first ca(Ya3 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yfo x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first D(fun p u=>Y9D input ctxt s0 k a p u D Site)Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ycg a x z bs tx Snap(Ycg x en z bs tx(Yd3 x x en bs tx eq_refl(Yji x bs tx))Step))).
Qed.
Lemma YiRR sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y73 h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h -> (forall x,reached YbT h gc_col x ->forall site args,YN site(strlit "increment_nonce")args ->YhQ gc_col x(Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->evaluate(YbT,h)=(r,t) ->Yah r ->let P:=Yr5 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in P t \/exists m last,reached YbT h Yc4 m/\P m/\evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(YiRO cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r D Work Before After U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YiRQ sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End TrackCache.
End QcTp.
Module QcTq.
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
Import QgW Qbl1 Qblq Qbnj Qyx Qbfa QFh Qat QT QU QaE QQ QJ QfL QN Qdm.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiRS(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:let builder:=BuilderKeyBuffer buf in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Ydh cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run(R&item&address&L& (Placed&Cache) &Gap&J&High&Rows&Sep).
destruct(YUr s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_&Move&_).
split;[exact(Move sel R)|].
destruct(Ygtx s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yrz tx cacheTag)L ws item kb addr ret M Before After I A K Rows Cache Run)as(Next&Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(Ylq s ws bs item(proj1 Cache)Placed))as Base.
apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(YgyH s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia)Top).
Qed.
End TrackCache.
End QcTq.
Module QUJ.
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
Import QgW QdU Qat QT QU Qan Qa8 QaE Qgy QdV Qm4 QQ Qa9 QcR Qai QJ Qb0 QcTe QcTp QcTq Qkf QfL Qpv QN Qdm QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiRT(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem Seed.
exact(proj1(YiQ2 bs pl rows n bo arr tx log buf msg fence first ws kb X x z Seed(fun stamp=>YJu stamp x z hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X P T Al Span D B0 Keys Before After Mem))).
Qed.
Lemma YiRU(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:let builder:=BuilderKeyBuffer buf in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run Seed.
exact(proj1(YiQ2 bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed(fun stamp=>YiRS stamp s t bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel M Before After I A K Run))).
Qed.
Lemma YiRV sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycv bs tx msg fence first u ca in reached QG.entry_call boot YeB d ->reached YeB d(Yh guestFn_increment_nonce)s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yjh s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key R T U P Map Tbl Addr Ke Jo Sp Run End Seed.
exact(proj1(YiQ2 bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed(fun stamp=>YiQy stamp sel ws kb input ctxt initial k d s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D R T U P Map Tbl Addr Ke Jo Sp Run End))).
Qed.
Lemma YiRW sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcG start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yal bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Yjh en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look Seed.
exact(proj1(YiQ2 bs pl rows n bo arr tx log buf msg fence first ws kb sel en z Seed(fun stamp=>YiRP stamp sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look))).
Qed.
End QUJ.
Module QcTr.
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
Import Q8L QT QbR QaE Qb8 Qab QmM QcTc QJx Qgz QfL Qpv QNI Qb4 QN Qbs Qkf.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiRX(head:T)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yn2(Yc8 head) ->YIT head ->Yjh head bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall ev rec tail,YaI(Yc8 head)ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first(Yc8 head) ((ev,rec)::tail).
Proof.
intros Before After Root Fields B ev rec tail Chain.
refine(YiOc(Yc8 head)bs pl rows n bo arr tx log buf msg fence first((ev,rec)::tail)ws kb X(YiQ3 head(Yc8 head)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl B)_).
intros p r I b len Alloc.
pose proof(Yi1B head b Root Fields ev rec tail Chain p r I b len Alloc);lia.
Qed.
Lemma YiRY(post launch en:T)hp bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->table_heap_frame post launch hp hp ->Yfml post launch ->Yl en=Yl launch ->Yjh post bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjh en bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Frame(Gl&_)In Old.
apply(YiQ3 launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After In).
refine(proj1(YiQ2 bs pl rows n bo arr tx log buf msg fence first ws kb X post launch Old _)).
intros tag Seed.
exact(YiQp tag post launch bs pl rows n bo arr tx log buf msg fence first ws kb X hp hp Before After Frame(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Seed).
Qed.
End QcTr.
Module Qr4.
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
Import ListNotations.
Import QaC QcC Qjn Qhb Qfk Qat Qy9 Qb5p QaE QaI Qb8 Qb4h QJ QeG QcKY Qpg Qgw Qgz QaL Q9t Qar Qau Qae Qcx QfL.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Theorem YiRZ {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first address ws item frames:Yc7 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YGw s tx log address ->YbY s bs ws item ->sourceBase<=w2n ws ->Ych s ws bs ->w2n bs+80<=w2n log ->YfX bs pl rows n bo arr tx log buf msg fence first s frames.
Proof.
intros Active Seed W Low Place Before.
pose proof(YlB s bs ws item Low W)as Fit.
pose proof(Fit ws 40(or_introl(conj eq_refl eq_refl)))as(_&_&Bound).
destruct(Yetd s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Active ltac:(lia) (N.le_refl _)Seed)as(hp&os&fs&ws0&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
assert(Rt:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exists hp,os,fs,ws0;exact Layout).
pose proof(Yi17 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item W Low Place Rt)as Cache.
split;[exact Cache|].
assert(Old:forall u r,Yaz s u r ->forall c k,YV r c k ->w2n c+k<=w2n bs).
{ intros u r C c k Seg.
pose proof Layout as(H&Al&Max&BT&TF&FM&MF&FH&_).
assert(Live:Yaz s ws item).
{ exists hp;refine(conj H(conj Al(conj Max(conj Low _)))).
exact(YiR s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
pose proof(proj2(live_cache_unique s ws item u r Live C))as E.
subst r;exact(proj2(proj2(Fit c k(or_intror Seg)))). }
split;[intros u r C c k Seg;right;specialize(Old u r C c k Seg);lia|split].
- intros _ u r C p v I b len Rel c k Seg High.
pose proof Layout as(_&_&_&BT&TF&FM&_).
specialize(Old u r C c k Seg);lia.
- exists address,(w2n tx),nil;split;[lia|split].
+exists(n2w 0),nil;exact(conj J(conj Cap(conj Dir(conj Targets(conj Rt(conj Owners(conj Ext Reg))))))).
+split;[apply Yeqx|intros h r H R(src& [] &_)].
Qed.
  Definition storage_entry {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=let s:=Yc8 head in(exists address ws item,Yc7 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YGw s tx log address/\ YbY s bs ws item/\sourceBase<=w2n ws/\Ych s ws bs) \/ (exists(old:state 64 F)ws item kb hp oldTx oldMsg address,Yaz old ws item/\Yn old hp/\w2n hp<=w2n tx/\ YbQ s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ych s ws bs/\Yt4 bs oldTx oldMsg item/\ (forall b len,YV item b len ->YU log YP b len) /\ Yj7 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) \/ (exists ws kb X,Yjh head bs pl rows n bo arr tx log buf msg fence first ws kb X) \/Yip bs pl rows n bo arr tx log buf msg fence first s.
End Qr4.
Module QcTs.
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
Import QZ6 QbVe QbVf QhU Qb4n Qoh QFh Qat QZ Qag QvH QaF Qao QyX QaE Qey QQ Qac Qcp QJ Qgz QcTQ QeK QaQ QN Qar QG Qae Qnn QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiRa input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 64)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcK t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcK s u b len) -> (exists ws item,Yaz s ws item/\Yaz t ws item) /\ YfX bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_&_&_&ad&low&prior&_& (rn&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgJH start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(St&G&Mem).
pose proof(YTN s t _ M Fetch YgJJ Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YQy bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B Below;apply Mem;[exact B|lia]).
assert(Pt:Yn t hp)by(unfold Yn;rewrite G by(cbn;tauto);exact H).
assert(Keep:forall h os fs hot,YgV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot ->YgV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot).
{ intros h os fs hot R;pose proof(Yde s hp h H(proj1 R))as Eq;subst h.
exact(YgJI s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot R Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W). }
refine(YiPy s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ Keep _ Step).
- intros ws item Cache Place Gaps.
pose proof(Ylq s ws bs item Cache Place)as(_&Span).
destruct Cache as(h&H0&A0&Cap&L0&R).
pose proof(Yde s hp h H H0)as Eq;subst h.
split.
+exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(YiR s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Call).
*intros c len q Seg Fit;apply W.
-- unfold YA,YQy in*;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(YlB s hp ws item L0 R c len Seg)as(_&_&End).
unfold YA in Fit;lia.
+destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
pose proof R as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(YrD s t ws bs l u tab P S);[now rewrite E|].
intros;apply W;[left|];lia.
- intros address lo inner Rows.
exact(YgJL s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner hp old fresh warm Before After G J Dom Byte W Lay(Keep hp old fresh warm Lay)Rows).
Qed.
End QcTs.
Module QcTt.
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
Import QbED QcC Qoh Qfk Qat QZ QbFF Qb9H QDz Qb5Q QvH Qy9 Qxr QaE Qm4 Qog Qcv Qgz QeK Qvm Qbi QaL QaQ Qau Qae Qad Qnn.
Open Scope N_scope.
  Theorem YiRb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first address prior hp stop:Yr8 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->memaddrs t=memaddrs s ->be t=be s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yr8 t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ forall h r,Yn t h ->Ybj t h r ->Ygm prior(Yq r) ->Ybj s hp r.
Proof.
intros(rn&L&N&Cap&Dir&Targets& (h&old&fresh&warm&Lay) &Hist&Ext&Cover)Ptr Top Al Span Bs Ts J Log C Dom Byte Before After Keep.
pose proof(Yde s hp h Ptr(proj1 Lay))as E;subst h.
assert(W:Yesa s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm)by exact(conj N(conj Cap(conj Dir(conj Targets(conj Lay(conj Hist(conj Ext Cover))))))).
assert(Post:Yesa t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L stop old fresh warm).
{ apply(YfY3 s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm stop Before After W Top Al Span Bs Ts J Log C Dom Byte).
intros b len x R(Low&End).
destruct(YfY2 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm W b len R)as(_&_&Bound).
apply Keep;[|lia].
pose proof Lay as(_&_&_&BT&TF&_).
destruct R as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&S)]]]];try lia.
pose proof(Yf27 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm L q b len Lay Ext I S);lia. }
destruct Post as(Nt&Ct&Dt&Tt&Lt&Ht&Et&Vt).
split.
- exists rn,L;refine(conj Nt(conj Ct(conj Dt(conj Tt(conj _(conj Ht(conj Et Vt))))))).
exists stop,old,fresh,warm;exact Lt.
- intros h r P R Reg.
destruct(Cover _ Reg)as(q&I&Eq).
destruct(YDQ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L q Et I stop old fresh warm Lt)as(Q&_).
assert(q=r)by exact(Ya8 t stop h q r Q R Eq);subst q.
exact(proj1(YDQ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L r Ext I hp old fresh warm Lay)).
Qed.
Theorem YiRc {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp base:YfX bs pl rows n bo arr tx log buf msg fence first s frames ->Yn s hp ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->base<=w2n bs ->(forall ws item,Yaz s ws item ->base<=w2n ws) -> (forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcK t p b len -> (Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcK s u b len) \/w2n hp<=w2n b) -> (exists ws item,Yaz s ws item/\Yaz t ws item) /\ YfX bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)Ptr Kh Bs Ts Dom Byte Front Work Words Ws J L C Before After Step.
pose proof Cache as(h&H&Al&Max&BaseWs&W).
pose proof(Yde s hp h Ptr H)as Same;subst h.
assert(Top:Yn t hp)by(unfold Yn;rewrite Kh;exact Ptr).
pose proof(Work ws item Cache)as Bottom.
assert(Runtime:forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
{ intros owns Own.
apply(YfRy s t bs tx msg fence first owns _ base Own Tables(or_introl(YkT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first))Front Kh Bs Ts Dom Byte).
intros q P;pose proof(Yde s hp q Ptr P)as Eq;subst q;exact Words. }
pose proof(YlB s hp ws item BaseWs W)as Fit.
assert(Live:Yaz t ws item).
{ exists hp;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(YiR s t hp hp ws item W(N.le_refl _)Ws Dom Byte).
intros b len a Seg(Begin&End);specialize(Fit b len Seg);apply Words;[|lia].
destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof W as(_&_&_&Span&Ready).
pose proof(YtS s hp item Ready b len Seg);lia. }
split;[exists ws,item;auto|split;[|exact Runtime]].
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(Runtime _ Tables)))).
destruct Place as(l&u&Min&P).
pose proof P as(tab&b&k&v&c&S&Bound&_).
pose proof W as(_& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(YrD s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit(Yq item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_&_&End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k(or_intror Seg));lia. }
destruct(YiRb s t bs pl rows n bo arr tx log buf msg fence first address prior hp hp R Ptr Top Al(conj(N.le_refl _)Max)Bs Ts J L C Dom Byte Before After ltac:(intros;apply Words;lia))as(Rt&Back).
exists address,lo,prior;refine(conj Low(conj Rt(conj Fl _))).
intros h r Ht Ready Registered b len c k Alloc Seg.
pose proof(Back h r Ht Ready Registered)as Rq.
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(YcF s hp _ _ _ _ Contents Base Wide)as Bounds.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+exact(Apart hp r Ptr Rq Registered b len c k(or_introl Old)Seg).
+right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QcTt.
Module QcTu.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbVj QhU QcC Qb4n QbVl Qfk QgG Qg6 QZ Qag Qaw Qfb QbZ QvH QaF Qao QbI Qaz0 Qm8 QQ Qbd QJ QcJu Qgz QN QgC Qds QG Qae Qas Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem YiRd input ctxt s0 k(s t:state 64 HostMemory.HostMemory) (op:word 8)ev rec hp bs pl rows n bo arr tx log buf msg fence first frames:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (Yk0 op \/Ym8 s(w2n op)) ->mapped s ->Y7 s ->YaB s ev rec ->(Ym8 s(w2n op) ->Yad s ev) ->eval s Yar=Some(ValWord(w2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->YfX bs pl rows n bo arr tx log buf msg fence first s frames -> (forall key,List.In key YmO ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") /\ (forall key,List.In key Qb4n.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ exists base,base<=w2n bs/\(forall ws item,Yaz s ws item ->base<=w2n ws) /\ (forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros D start Ms Site Kind M Arena X Buffer Fetch Fr Gap Ptr Lim Call((ws&item&_& (lo&hi&_&tab&b&i&v&c&Gas&Bound&_) &Cache&_) &_).
pose proof Cache as(_&_&_&_&_&Name& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite Gas in Slot;injection Slot as Eq;subst tab.
destruct(YLx input ctxt s0 k s D Site)as(block&kb&_&_&Key&_).
destruct(Yhyn input ctxt s0 k s ws kb D Site Name Key)as((Front&_& (digits&Origin&Room) &_) &_).
assert(Each:forall w q,Yaz s w q ->w2n ws<=w2n w).
{ intros w q Curr;destruct(live_cache_unique s ws item w q Cache Curr)as(-> & ->);lia. }
pose proof(Yap _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Call)as Ws.
assert(Small:w2n ws<=w2n bs)by lia.
pose proof(YcS s ev rec X)as Floor.
destruct Kind as[Ar|Mem].
- assert(Low:Yh6 start ws).
{ intros d H;pose proof(Yde _ digits d Origin H)as Eq;subst d;exact Room. }
destruct(YgJR input ctxt s0 k s t op ws D Ms Site Ar Fetch Call Low(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Floor(conj Gap(proj1 X)))))))as(_&Keys&_&J&W).
split;[intros key I;apply Keys,in_or_app;now left|].
refine(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _))))).
change(w2n Yy)with scratchStart in Lim;intros;apply W;lia.
- pose proof(YT4 start s Ms(Yab guestAst _ s0 D)Site)as Rdy.
destruct(YgDX input ctxt s0 k s t _ ev rec hp D Site Mem Rdy M Arena X(Buffer Mem)Fetch Fr Floor Gap Ptr Lim Call)as(_&Keys&W).
pose proof(YTN s t _ M Fetch(YgJU s _ Mem)Call)as J.
refine(conj Keys(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _)))))).
intros;apply W;lia.
Qed.
End QcTu.
Module QcTv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgG Qg6 Qat Qaw Qgi Qfb Qd5 Qan QaF Qcn FrameIterationWork Qa5 QbU Qam QbR QaG QbI Qah Qcs QaE Qm4 Qbr QaR QQ QaI QbF Qac Qh3 Qai Qcj QaA Qb9 QpS QJ Qab Qaj QvL QcTs QcL8 QcKa Qpg Q6n Qov QlL Qgw Qgz QcTt QcTu QeK QY QaQ QN QG Qap Qa3 Qas.
Import QhE QwJ Qnn QcC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiRe input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x -> ((Yk0 op \/Ym8 a(w2n op)) \/w2n op=64 \/w2n op=92) ->w2n YG<=w2n bs ->Y7 a ->(forall ev,YE a ev ->Ym8 a(w2n op) ->Yad a ev) ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YrW start bs pl rows n bo arr tx log buf msg fence first x -> (exists ws item,Yaz x ws item/\Yaz y ws item) /\ Yip bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Kind Front Arena Buffer Fetch Call Before After(Full&Old&Owned&Order&Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_) &Pack).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l&X) &_).
assert(Ca:YaI a ev rec tail).
{ pose proof(f_equal(@globals 64 _)Entry:globals a=globals x)as G.
unfold YaI;rewrite G;exact(conj E(conj Cur(YhJ x a ev rec _(f_equal(@memory 64 _)Entry)Spill))). }
pose proof(Ygw x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(Yho start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(Yi3 x a bs tx msg fence first _(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)R)as Ra.
destruct(YBY x a bs tx msg fence first Entry Owned)as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&_).
pose proof(YEW x a Entry Order)as Ord.
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(proj1 Xa)as Sx.
specialize(Buffer ev(proj1 Ca)).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx))as Sa.
assert(Class:(((Yk0 op \/w2n op=64) \/w2n op=92) \/Ym8 a(w2n op)))by tauto.
pose proof(Yzm x a msg Entry Old)as Floor.
pose proof(fun Q=>Yi2h input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns Q D Site Class Front Buffer Arena Fetch Ma Nest Xa Ca Rt Call Floor)as Step.
destruct(Step _(conj(YiMp a ev rec tail Ca)Ord))as(Keep&Xu&Obs&Backward&_).
pose proof(YiMq a u ev rec tail root stack Ca Nest(proj1(proj1 Xu))Obs)as Cu.
assert(Back:Ycx u bs tx msg fence first((ev,rec)::tail) ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK u p b len ->Ycx a bs tx msg fence first((ev,rec)::tail) /\ exists x0 y0,List.In(x0,y0)((ev,rec)::tail) /\YcK a x0 b len).
{ intros _ p r I b len Rs;exact(conj Ra(Backward ev rec tail Cu p r I b len Rs)). }
assert(Both:(exists ws item,Yaz a ws item/\Yaz u ws item) /\ YfX bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\ (forall region,YZ a bs tx msg fence first region ->YZ u bs tx msg fence first region)).
{ destruct Kind as[Kind|[Block|Transient]].
2:{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Block in Fetch.
exact(YiRa input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _ D M Site Fetch Fe(YcS a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
2:{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Transient in Fetch.
exact(YiQB input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _ D M Site Fetch Fe(YcS a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
destruct(YiRd input ctxt s0 k a u op ev rec hp bs pl rows n bo arr tx log buf msg fence first _ D M Site Kind Ma Arena Sx Buffer Fetch Fe Gap Hp Hi Call Sa)as(Keys&Ws&J&base&Low&Work&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YiRc a u bs pl rows n bo arr tx log buf msg fence first _ _ hp base Sa Hp(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte Low Work Words Ws(J journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))Before After _).
intros C p r I b len Rs;left;exact(Back C p r I b len Rs). }
destruct Both as((ws&item&LiveA&LiveU) &Both).
split.
{ exists ws,item;change(Yaz(Yl x)ws item/\Yaz(Yl y)ws item).
rewrite<-Entry,End;exact(conj LiveA LiveU). }
exact(YiMs start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End Time Nest Spill Launch Xu Obs(proj1 Both)).
Qed.
Lemma YiRf start(x y:S)bs pl rows n bo arr tx log buf msg fence first:Yl y=Yl x ->clock y<=clock x ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->Yip bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Same Time(Full&Old&Owned&Order&Store).
intros e r rest(A&B&Ch).
rewrite(f_equal(@globals 64 _)Same:globals y=globals x)in A,B.
exact(YgL bs pl rows n bo arr tx log buf msg fence first x y _ Same(Store e r rest(conj A(conj B(YhJ y x e r _(eq_sym(f_equal(@memory 64 _)Same))Ch))))).
Qed.
Definition YiRg(a:S)(op:word 8):=Yk0 op \/w2n op=64 \/w2n op=92 \/ (Ym8 a(w2n op) /\forall ev,YE a ev ->Yad a ev).
Lemma YiRh a op:YiRg a op -> ((Yk0 op \/Ym8 a(w2n op)) \/w2n op=64 \/w2n op=92) /\ (forall ev,YE a ev ->Ym8 a(w2n op) ->Yad a ev).
Proof.
unfold YiRg;intro H;split;[tauto|].
intros ev Act Mem.
destruct H as[Ar|[B|[T|(_&Ready)]]];[| | |exact(Ready ev Act)].
- assert(Fit:w2n op<=9 \/w2n op=74).
{ destruct Ar as[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];lia. }
destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
Qed.
Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YrW start bs pl rows n bo arr tx log buf msg fence first.
Definition YiRi(Live:S->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->source_work YF YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x -> (YbE(dec_clock x)y j ->Yip bs pl rows n bo arr tx log buf msg fence first y) /\ (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u -> ~Ye5 a op ->~YiRg a op ->Yip bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.
Theorem YiRj input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YiRi start head lower bs pl rows n bo arr tx log buf msg fence first Live ->YiMv start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At U P Front Before After Rest x y j Past On Run Next Low W Lx History Ly Old.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ pose proof(YiRf start x y bs pl rows n bo arr tx log buf msg fence first Same ltac:(lia)Old)as Done.
split;intros;exact Done. }
destruct(Rest x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(YiRg a op))as[Placed|R].
- destruct(YiRh a op Placed)as(Kind&Buffer).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(proj2(YiRe input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia)Kind Front Arena Buffer Fetch Call Before After Old)).
- exact(Other pc u op NC Pc Site Fetch Call End No R).
Qed.
End QcTv.
Module QqO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgG Qe5 Qat QaF Qcn FrameIterationWork Qa5 QbU Qam QaG QbI Qcs Qbr QaR QQ QaI Qb8 Qac QaA Qb9 Qlk QJ Qab Qna QhE Qpg Q6n Qgw QcTv QN QG Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YrW start bs pl rows n bo arr tx log buf msg fence first.
Definition YiRk(Live:state 64 F->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->source_work YF YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x -> (YbE(dec_clock x)y j ->Yip bs pl rows n bo arr tx log buf msg fence first y) /\ (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u -> ~Ye5 a op ->reached driver head Yz a ->List.In(w2n op)YfP ->Yip bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.
  Definition YiRl(head:S)lower(Live:S->Prop):=forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->live_history Live head x ->forall a(op:word 8),Yl a=Yl x ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->Ym8 a(w2n op) ->forall ev,YE a ev ->Yad a ev.
Theorem YiRm(start head:S)cut bs pl rows n bo arr tx log buf msg fence first Live:mapped start ->YkM head cut Live ->YiRl head(cut+1+1)Live ->YiRk start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiRi start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros M Fuel Buff Writers x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
assert(Time:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qb8.Ye8 x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head Yz a)by exact(Yka _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(Yi2q a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold YiRg.
+now left.
+right;now left.
+right;right;now left.
+right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia)Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(YHi start a x(proj1 M)Site eq_refl(Fuel x Past On Time History a op eq_refl LocalSite Fetch(or_introl Range))).
Qed.
  End QqO.
Module Qsg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa5 QaR QaI Qb9 QJ Qab QlO QiH QhE Qjw Qpg QqO QcF QN Qa3 Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
End Driver.
End Qsg.
Module QcTw.
Import QcTN Qi6 QuC QcTH Qj5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8L Qat Qgi Qkh QaF FrameIterationWork Qa5 QbR QaG Qah Qcs QaE Qbr QaR QQ QaI QbF Qb8 Qai Qb9 Qfg QJ Qab Qaj Qq2 QcKa Qpg Q6n Qgz QwJ Qb4 QN QG Qa3.
Import QhE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qgw Qux.
Local Opaque evaluate Yi guestAst.
Theorem YiRn input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->YhY start cut ->Yib start(cut+1) ->cut+1<=clock head -> (Yn2(Yc8 head) ->YIT head ->forall ev rec tail,YaI(Yc8 head)ev rec tail ->YfX bs pl rows n bo arr tx log buf msg fence first(Yc8 head) ((ev,rec)::tail)) ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head).
Proof.
intros D start At U P Ready Auth Prologue Low Head.
pose proof(YiPn input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof Prologue as Transfers.
pose proof(proj1(YmU start cut(cut+1)ltac:(lia)Auth))as Rows.
pose proof(YHZ input ctxt s0 k(cut+1)D(Yiv _ _ Ready)Rows Transfers U P head ltac:(lia)At)as Root.
pose proof(YiPe input ctxt s0 k cut D U P(proj2 Auth))as Fields.
pose proof(YiPq input ctxt s0 k cut D U P(YiPb input ctxt s0 k cut D U P Ready(YiPd input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields)) (Yiv _ _ Ready)Rows Transfers head At Low)as RootPlace.
exact(YiMx input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At U P ltac:(lia)Root RootPlace Seed Head).
Qed.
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
Import ListNotations.
Import QaC Qat QaE QaI Qb8 Qai Qfg QJ Qq2 Qpg Qgw Qgz QcTP Qau QG QcTr QfL.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qr4 Qux.
Local Opaque evaluate guestAst.
Theorem YiRo input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->YhY start cut ->Yib start(cut+1) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YiMu start head(cut+1)bs tx msg fence first Live ->YiMv start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiLK start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiHD start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Before After Initial Packets Steps.
refine(YiMw input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live D At Before After _ Packets Steps).
intro Time;refine(YiRn input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At U P Ready Auth Prologue Time _).
intros Root Fields ev rec tail Chain.
destruct(Initial Time)as[(address&ws&item&Active&Seed&W&Low&Place)|[ (old&ws&item&kb&hp&oldTx&oldMsg&address&Cache&H&Early&Prefix&Place&Gaps&Journal&State)|[(ws&kb&X&Bundle)|Chains]]].
- exact(YiRZ(Yc8 head)bs pl rows n bo arr tx log buf msg fence first address ws item _ Active Seed W Low Place Before).
- exact(YiPt old head bs pl rows n bo arr tx log buf msg fence first ws item kb hp oldTx oldMsg address Root Fields Cache H Early Prefix Place Gaps Journal ltac:(lia)State ev rec tail Chain).
- exact(YiRX head bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Root Fields Bundle ev rec tail Chain).
- exact(Chains ev rec tail Chain).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgG Qg6 Qat Qgi Qan QaF FrameIterationWork Qa5 QbR QaG QbI Qah Qcs QaE Qbr QaR QQ QaI QbF Qai Qb9 Qfg QJ Qab Qaj Qq2 QcKa Qpg Q6n Qgw Qr4 Qgz QaQ QN QG Qa3.
Import QhE QwJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcTv Qux.
Local Opaque evaluate Yi guestAst.
Theorem YiRp input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->YhY start cut ->Yib start(cut+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YiMu start head(cut+1)bs tx msg fence first Live ->YiRi start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiLK start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiHD start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Packets Steps.
exact(YiRo input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live D At U P Ready Auth Prologue Before After Initial Packets(YiRj input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live D At U P Front Before After Steps)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgG Qe5 Qat Qan QaF FrameIterationWork Qa5 QaG QbI Qah QaJ Qcs QaE Qbr QaR QQ QaI Qb8 Qai Qb9 Qfg QJ Qab Qq2 Qna QhE Qpg Q6n Qgw Qr4 QcTv QbV QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QqO Qux.
Local Opaque evaluate Yi guestAst.
Theorem YiRq input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->YhY start cut ->Yib start(cut+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YkM head cut Live ->YiMu start head(cut+1)bs tx msg fence first Live ->YiRl head(cut+1+1)Live ->YiRk start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiLK start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiHD start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Packets Buff Steps.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(YiRp input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live D At U P Ready Auth Prologue Front Before After Initial Packets(YiRm start head cut bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Steps)).
Qed.
Theorem YiRr input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->YhY start cut ->Yib start(cut+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YkM head cut Live -> (forall high,cut<=high -> (YiLK start head(high+1+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiHD start head(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live) ->YiMu start head(high+1)bs tx msg fence first Live/\ YiRl head(high+1+1)Live/\ YiRk start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live) ->YiLK start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiHD start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Rule.
enough(All:forall(budget:nat)high,cut<=high ->clock head<high+1+N.of_nat budget ->YC QG.entry_call start(high+1) ->YB QG.entry_call start(high+1) ->YiLK start head(high+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiHD start head(high+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live)by exact(All(N.to_nat(clock head))cut ltac:(lia)ltac:(lia)U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- split.
+intros x y j Past On Run Next Lx Hx Ly Low.
pose proof(Yay _ _ _ _(Yck head x Past))as Le.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T;lia.
+intros x Past On Time.
pose proof(Yay _ _ _ _(Yck head x Past));lia.
- destruct(Ycn _ _ _ Uh Ph)as(Up&Sp).
destruct(Rule high H(IH(high+1)ltac:(lia)ltac:(lia)Up Sp))as(Packets&Buff&Steps).
refine(YiRq input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first Live D At Uh Ph(setter_tables_up _(cut+1) (high+1)ltac:(lia)Ready)_(Y4A _(cut+1)(high+1)ltac:(lia)Prologue)Front Before After _ _ Packets Buff Steps).
+exact(YmU start cut high H Auth).
+intro Time;exact(Initial ltac:(lia)).
+intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qe5 Qg6 Qat Qb1 Qdw Qan QaF Qa5 QaG QbI Qnh QaE QaR QQ QaI Qb8 Qai Qb9 Qfg QJ Qab Qaj Qq2 QrV Qna QlO QiH QjP QhE Qqg Qjw Qpg Qr4 QqO Qjp Qj1 QjK QcF Qb4 QaQ QN QgC QG Qa3 Qay Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qsg Qux.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Lemma YiRs(start s:state 64 HostMemory.HostMemory)lower: (forall high,lower<=high ->YiMW start(high+1)) ->code start=Yi ->reached QG.entry_call start driver s ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver s Yb7 x ->YbC x log) ->YZ s bs tx msg fence first owns ->Yjv s msg owns -> (Yn2(Yc8 s) ->Ypo s bs msg(Yc8 s)) -> (forall child,YE s child ->Ybi s child msg) -> (forall ev,YE s ev ->Ybk s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ynu owns s ->YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YkM s lower L ->YiMT start s(lower+1)bs tx msg fence first(payment_history L s) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a(lower+1) ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) -> (forall high,lower<=high -> (YiLK start s(high+1+1)bs tx msg fence first L pl rows n bo arr log buf/\ YiHD start s(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) -> (forall x,live_history L s x ->Yan Yaq x=true ->high+1+1<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x) ->YiLH s(lower+1)bs tx msg fence first L ->YiRk start s(high+1)bs pl rows n bo arr tx log buf msg fence first L) ->YiLK start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\ YiHD start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D Eq U P Ready Auth Prologue Front Before After Entry Rule.
subst start.
refine(YiRr input ctxt s0 k s lower bs pl rows n bo arr tx log buf msg fence first L D At U P Ready Auth Prologue Front Before After Entry Fuel _).
intros high H Pair.
assert(Heads:forall x,live_history L s x ->Yan Yaq x=true ->high+1+1<=clock x ->YhO(set_clock k s0)s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(YiMZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(set_clock k s0)s(high+1) (Seed high H)Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _(conj _(conj Pair _))_).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Cut&Same&Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(Earlier:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia) (ex_intro _ pre(conj Past(conj On(conj Earlier(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
split;[intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time)))|].
split;[|exact(Rule high H Pair Heads(YiMY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(set_clock k s0)s lower Code At Empty M Own Room Target Balance Fuel Dispatch))].
intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YE in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as<-;exact Buf.
Qed.
End Driver.
End QcTw.
Module QcTx.
Import Qj5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat Qgi Qkh FrameIterationWork Qa5 Qbr QaR QaI QbF QJ Qab QcKa Qpg Q6n QwJ QN Qa3.
Import QhE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qgw.
Local Opaque evaluate Yi guestAst.
End QcTx.
Module QcTy.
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
Import ListNotations.
Import Qat QaI QJ Qpg Qgw Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Local Opaque evaluate guestAst.
End QcTy.
Module QcTz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat Qgi FrameIterationWork Qa5 Qbr QaR QaI QbF QJ Qab QcKa Qpg Q6n Qgw QN Qa3.
Import QhE QwJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcTv QcTx.
Local Opaque evaluate Yi guestAst.
End QcTz.
Module QcU0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat FrameIterationWork Qa5 Qbr QaR QaI QJ Qab QhE Qpg Q6n Qgw QcTv QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqO QcTx QcTz.
Local Opaque evaluate Yi guestAst.
End QcU0.
Module QcU1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa5 QaR QaI Qb9 QJ Qab QlO QiH QhE Qjw Qpg QqO QcF QN Qa3 Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qsg.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
End Driver.
End QcU1.
Module Qxx.
Import QmM Qtk Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZY Qbmx QLm QbNG Qat QT QU QbFB QfX QaF QfE QaE QaU QbF8 QQ Qbd QaA Qb9 Qcp QJ Qab Qaj QfL Qud QrL QgM QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Lemma YiRt(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:let Q:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->(Q t/\Qda.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t)) ->Q u/\Qda.account_snapshot s u bs tx.
Proof.
intros Q M Before After K Fetch Call Step.
split.
{ refine(YiQ4 cacheTag s u op bs pl rows n bo arr tx log buf msg fence first ws kb X M Before After K Fetch Call _).
intros h t r At Eq Run Flow End.
destruct(Step h t r At Eq Run Flow End)as((P&_) &Err);exact(conj P Err). }
destruct(YaD YF Yz s)as(j&W).
pose proof(Yix _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgS s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXi _ s _ z op rv C Cen Hop DL Run)|exact(YfXQ _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Yd3 s t(set_locals(locals s)z)bs tx Fin(proj2(proj1(Step h t _ At En Hr I(fun _ _=>Fin))))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXj _ s _ z op exn C Cen Hop DL Run)|exact(YfXR _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as((Layout&Snap) &Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YiC t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yup entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(Yd3 s last u bs tx End _).
refine(Ycg s entry last bs tx(Yd3 s t entry bs tx Fin Snap)_).
exact(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X entry last(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)D B(fun a Bound=>Words a ltac:(lia))).
Qed.
End TrackCache.
End Qxx.
Module QcU2.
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
Import QaC QbbH Qat QZ QT QU Qvk Qaa QaE QQ Qac QJ QcTb QcTf Qda QbLm QkQ Qbi QaL QN Qar QG Qay QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma region_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s ->YS bs pl rows n bo arr tx log builder fence first reg len ->w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->Qda.account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)H D B Own Before After Keep.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(Y5w s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold YA in Cell;unfold YU in Apart;apply Keep;lia.
Qed.
Theorem YiRu {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbK s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YD bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Qda.account_snapshot s t bs tx.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases Post.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEt QG.entry_call start s t hp log tab(YD bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgVB s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Ycg s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yd3 en fin t bs tx Ft _).
refine(YiR0 en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YD bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfqN QG.entry_call start s t hp log tab(YD bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(region_snapshot s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YP R H Dom Byte Own Before After _).
intros a _ _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
+destruct(YgVB s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Ycg s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yd3 en fin t bs tx Ft _).
refine(YiR0 en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End QcU2.
Module QcU3.
Import QCA.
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
Import QhH Qbw Qbf QaD QFt QbNi QbIS QbFM QbNg Qex Qat QT QU Qw8 Qd8 QLG QvH Qww Qvk Qnr Qhq QaE QQ Qa9 Qbb Qax Qac QId Qj6 Qaf Qaq QbLs QJ QgS QcU2 Qda QY QaL QN SiteTracker QG Qay Qbx QHD Qae Qaz QanG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import list.
Import alist.
Lemma YiRv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n buf)52 ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Qda.account_snapshot s t bs tx.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp&old&fresh&warm&H&_).
refine(region_snapshot s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
Theorem YiRw {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=Yfvv::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YD bs) ->YbK u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Qda.account_snapshot u t bs tx.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y4X _ _ _ _ _ Call))). }
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeV3 u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfvu u f Yfvv rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcW u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Ycg u en _ bs tx(Yd3 u u en bs tx eq_refl(Yji u bs tx))_).
refine(Yd3 en z(empty_locals(set_locals(locals u)z))bs tx eq_refl _).
refine(YiRu start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycr(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qj6.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV5)as ->.
destruct(YfqT false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV6)as ->.
right;exact(conj Visit Body).
Qed.
Theorem YiRx {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YBf e ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YBf,e)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Qda.account_snapshot e t bs tx.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YF0 in Hi;lia).
cbn[YBf Yh guestFn_set_transient_storage body]in Run.
destruct(Yxj YBf e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qhq.lookup_body e _ _ _ _ _ _ _ _ C En1 YeV9)as ->.
destruct(YjL(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YFw(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yda _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb2 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDR e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YiRv e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia) (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YD bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-Qda.account_snapshot _ ?last _ _=>pose proof(Ycr last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;refine(Yd3 e t2 last bs tx eq_refl _)end.
destruct(YfgF _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(Ycg e x2 t2 bs tx Pair2 _).
exact(YiRw start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(Yda _ _ _ _ C Ln)as C2.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeSp _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoO in D.
injection D as<-;injection E as<-;apply YeKY;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(stop:=Yac h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(Yxr x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yac;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with|-Qda.account_snapshot _ ?last _ _=>pose proof(Ycr last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;refine(Yd3 e t4 last bs tx eq_refl _)end.
assert(K5:Ya x5(strlit "k")(YD bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Ycg e x2 t4 bs tx Pair2 _).
refine(Ycg x2 x5 t4 bs tx _ _).
+pose proof R2 as(_& (_&_&_&_&_&RM2&_) &_).
pose proof R5 as(_& (_&_&_&_&_&RM5&_) &_).
refine(region_snapshot x2 x5 bs pl rows n bo arr tx log builder msg fence first h log YP RM2 _(eq_trans D5 D4') (eq_trans B5 B4)ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After(fun a E _=>Keep a E)).
unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+exact(YiRw start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QcU3.
Module QcU4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QkO QeR Qbf QbNm QtI QPE QbNk QFt QbIR QbNj QbIU QbOE QbIT Qat QZ QT Qa2 QDr Qvk Qaa Qao Qhq QaE QaU QqW QQ Qa9 Qy6 QfH Qac QdH Qj6 Qcp QJ Qaj QOR QcU3 QcU2 Qda QfU Qb5T QY QN Qar Qyv SiteTracker QG QKH Qay Qbx Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiRy {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r:let builder:=BuilderKeyBuffer buf in let Q:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx -> (forall tab,Yj h tx 64=Word tab ->w2n log+YP<=w2n tab) ->Ya6 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->Q t/\Qda.account_snapshot h t bs tx/\(forall a,Yfxc bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\Ya6 t ev rec.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfxc bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YA in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\Qda.account_snapshot h x bs tx/\(forall a,Yfxc bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya6 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_).
refine(Ycg h x y bs tx PairX(region_snapshot x y bs pl rows n bo arr tx log builder msg fence first top log YP RM Ptr D B ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a _ _;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YiC x y ev rec E Current)]. }
refine(Yzk x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y2W(Yh guestFn_op_tstore)h P Move YL8 _ M tstore_checked r t(conj Rows(conj(Yji h bs tx)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YL8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yz7 f=true \/f=strlit "charge_gas").
{ unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yt8;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YEu _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_&MaxX&_).
refine(Ycg h x z bs tx PairX(region_snapshot x z bs pl rows n bo arr tx log builder msg fence first top log YP RM Ptr D B ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a End _;apply LowW;exact(N.le_trans _ _ _ End MaxX). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(Yxr x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbL key 7 f((proj1(forallb_forall _ _))Check f(YCi f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb2 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxa guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7o x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_).
refine(Ycg h x z bs tx PairX(Y9S x z bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D B _)).
intros hi a _ L0 _ _ _;apply Words;right;lia.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*apply(Yfxb x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeVI h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yda _ _ _ _(proj1 M)At)as C.
pose proof(Yfxb x z ev rec Fr Current(YfgD x z args b ls rt o C En Body) (YfgH h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeV(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(Qyv.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeVJ)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ At))as Hit.
destruct(Yfvy start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qj6.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfxd bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcW x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
refine(Ycg h x z bs tx PairX _).
refine(Ycg x en z bs tx(Yd3 x x en bs tx eq_refl(Yji x bs tx))_).
exact(YiRx start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qj6.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(YcW x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QcU4.
Module QcU5.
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
Import extra.
Import QaC Qbr5 Qbr4 QbNG QFt Qat QZ Qja QJ8 QDr QI6 Qvk QaF Qao QyX QyM QaE QQ Qac Qcp QJ QgS Qaj QOR QvL QcU4 Qda QaL QN QG QaT Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_snapshot {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(y:state 64 F):=Yam y bs pl rows n bo arr tx log builder msg fence first/\ Qda.account_snapshot s y bs tx.
Lemma YiRz {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first in forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y.
Proof.
intros Q;intros x y[F0|(_&D0&B0&Keys&_)]Mem(RM&Snap).
- split;[exact(Ycr x y _ _ _ _ _ _ _ _ _ _ _ _ F0 RM)|exact(Yd3 s x y bs tx F0 Snap)].
- split.
+exact(proj1(Yh47 bs pl rows n bo arr tx log builder msg fence first x x y(conj RM(Yh40 x x bs tx msg eq_refl))D0 B0(fun key J=>Keys key(in_or_app _ _ _(or_introl J)))Mem)).
+refine(Ycg s x y bs tx Snap(Y3u x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D0 B0 _)).
intros a _ End _ _;exact(Mem a End).
Qed.
Theorem YiS0 input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo items:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya6 s ev rec ->Yaw s ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Qda.account_snapshot s t bs tx.
Proof.
intros builder D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(YkZ input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first).
pose proof(YiRz s bs pl rows n bo arr tx log builder msg fence first)as Keep.
assert(Result:YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya6 t ev rec).
2:{ exact(proj2(proj1(proj2 Result))). }
refine(Yfuv Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 9)Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcW s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiC s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(YiRy start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r M Hit Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&Snap&Same&St).
split;[exact Ry|split;[|exact St]].
pose proof Ry as(_& (_&_&_&_&_&RB&_) &_).
exact(conj RB(Ycg s h y bs tx(Yd3 s s h bs tx Eq(Yji s bs tx))Snap)).
Qed.
End QcU5.
Module Q3x.
Import QcTf Qda QgS QaL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlg QaD Qjr QbI0 Qat QZ QT QU Qcq Qao QQ Qha QbF Qbn Qab Qbv Qbl Qls QN Qau QaT Qc2 QiN Q5V QYy.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import alignment.
Theorem YiS1 {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first r addr ret:YH ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yq r) ->Yj s msg 152=Word(Yq r) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Qda.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Run.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybs.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s ev 168(Y8(memory s)ev 168)Ev D(Ybs s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
refine(Yd3 s fin t bs tx FrT _).
refine(Ycg s en fin bs tx(Yd3 s s en bs tx eq_refl(Yji s bs tx))_).
refine(YiQz en fin bs pl rows n bo arr tx log builder msg fence first true(Build_record_table 152 20 24 4) (Yq r)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C) (or_introl eq_refl)S152 M eq_refl _).
left;exists addr,(n2w 1);exact(conj eq_refl(conj eq_refl SetCall)).
Qed.
Theorem YiS2 {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first r addr c ret:YH ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yq r) ->Yj s msg 152=Word(Yq r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Qda.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YKl Y0M panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(panLang.If YKl Y0M panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
refine(Yd3 s u t bs tx EndFrame _).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKl eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(Yd3 s fin u bs tx Inner _).
refine(Ycg s en fin bs tx(Yd3 s s en bs tx eq_refl(Yji s bs tx))_).
exact(YiS1 en fin ev bs pl rows n bo arr tx log builder msg fence first r addr rv Fr(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C)M Ev S168 S152 eq_refl WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(Yji s bs tx).
Qed.
Lemma YiS3 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b c ck:mapped s ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YB5 ck,s)=(None,t) ->Qda.account_snapshot s t bs tx.
Proof.
intros M(N&Ix&LF&LH)Addr Cw E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyA s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(Yd3 s z t bs tx Ft _).
refine(Ycg s en z bs tx(Yd3 s s en bs tx eq_refl(Yji s bs tx))_).
exact(YiS2 en z ev bs pl rows n bo arr tx log builder msg fence first a(ev+n2w 240)%w c rv Fr(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152 eq_refl eq_refl Body).
Qed.
End Q3x.
Module QcU6.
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
Import QjC QbNE QhU Qmq QcC Qjn Qhb Qyx QbcI QcQ Qat QT Qag QU QP7 Qan QaF QSf Qah QQ QbO Qt5 Qod QxQ Qb9l QYh QY6 Qac Qai Qog Qaf QJ Qb0 QgS QnN QY Qbi QaL QaQ QQX QN Qar QG Qae Qbs QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Lemma YiS4(base:word 64)input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_account)s ->Ya5 start base ->owns base 40 ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YHt(Yh guestFn_get_account)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first owns/\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf3g input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Y9D input ctxt initial k sys after_block_read en D Sys(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(h&os&fs&ws&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hh,H;rewrite H in Hh;injection Hh as<-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(Yfum base en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.
Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>YZ u bs tx msg fence first owns in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\Yfm s bs key \/Yfr s tx 8 20 key/\Yfr s bs 72 20 key) ->Ya s(strlit "addr")key ->YHt root scope(fun u=>RM u/\RO u/\frozen owns base s u) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Mode Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YNH input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycr u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YhI u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YJl u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YtW u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(Yfum base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
destruct Mode as[(Kp&Kb)|(Kp&Kb)].
2:{ exact(resident_frozen root scope en last s base key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR(YoG s en tx 8 20 key Fr Kp) (YoG s en bs 72 20 key Fr Kb)(Ad key Ka)Witness Opt). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(YiP s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yful base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem YiS5 input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya5 start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\Yfm s bs key \/Yfr s tx 8 20 key/\Yfr s bs 72 20 key) ->Ya s(strlit "addr")key ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych s ws bs ->Ych t ws bs/\ YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
pose proof Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Mode Ka(YiS4 ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sys At Work WsR Sponge P88)Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a L U0;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in Low;lia. }
refine(YP5 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YfXt s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(YiR s t hp stop ws item C Grow _ Dom B _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtS s hp item Ready b len Seg);lia.
Qed.
End QcU6.
Module QcU7.
Import QS4 Q3x Qda QOR QaC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QeR Qjr QXJ QbI5 QZY QbVt QPE Qyx QYy QbW7 QFt QbW1 QbI0 Qat QfK QU QkL Qoo Qaw Qan Qvk QaF Qaa QcT Qah Qql QaE Qgy QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai Qcp QJ Qb0 Qeq Qab Qaj QcU6 QY QN QkG QG QKH Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiS6 input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall(if ext then strlit "code" else strlit "a")(YR7 ext)(Yxw ext)[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true -> (Yel(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->Ya5 start ws ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let C:=fun x=>Yo1 x ws item kb bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in(ext=true ->forall en z v aa ak,reached main sys(YB8 ext)en ->Y7 en ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YB8 ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->Rows en ->C en ->(Ya6 z ev rec/\Rows z/\C z) /\Qda.account_snapshot en z bs tx) ->Rows h ->C h ->(Ya6 t ev rec/\Rows t/\C t) /\(Qda.account_snapshot h t bs tx).
Proof.
intros D start main Shape Ct Ch Sys At Work Bh Sponge U P Run Good Low Before After C Rows Code Init Ch0.
set(Snap:=fun x=>Qda.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x -> (forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Ycg h x y bs tx Prior(Y3u x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
assert(Op:forall x y,Rows x ->Snap x ->YlP x y ->Snap y).
{ intros x y R X(_&D0&B0&W);exact(Advance x y R X D0 B0 W). }
pose proof(Yji h bs tx)as Start.
assert(Transport:forall x y,Yl y=Yl x -> (Ya6 x ev rec/\Rows x/\C x) /\(Snap x) ->(Ya6 y ev rec/\Rows y/\C y) /\(Snap y)).
{ intros x y Eq((St&Rx&Cx) &Prev).
split;[|exact(Yd3 h x y bs tx Eq Prev)].
split;[exact(YiC x y ev rec(f_equal(@Yx _)Eq)St)|].
split;[exact(YcW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rx)|].
exact(Yp8 x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx). }
assert(Operand:forall x y,YlP x y ->C x ->C y).
{ intros x y(G&Dom&Byte&Keep) (Placed&Cache).
split.
- apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia.
- refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);intros;now rewrite G. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yfe4 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(DoneInv& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[split;[|exact(Op h t Init Start Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(Yzk h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Init)(Operand h t Done Ch0)))|apply(Transport l1 t F1)].
pose proof(Op h u1 Init Start Keep1)as Snap1.
pose proof(Yzk h u1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep1 Init)as Rows1.
pose proof(Operand h u1 Keep1 Ch0)as C1.
destruct(Yfe7 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Transport l2 l1 F2).
pose proof(Op u1 u2 Rows1 Snap1 Keep2)as Snap2.
pose proof(Yzk u1 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep2 Rows1)as Rows2.
pose proof(Operand u1 u2 Keep2 C1)as C2.
destruct(Yfe5 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(DoneInv& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[split;[|exact(Op u2 l2 Rows2 Snap2 Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(Yzk u2 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Rows2)(Operand u2 l2 Done C2)))|apply(Transport l3 l2 F3)].
pose proof(Op u2 u3 Rows2 Snap2 Keep3)as Snap3.
pose proof(Yzk u2 u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep3 Rows2)as Rows3.
pose proof(Operand u2 u3 Keep3 C2)as C3cache.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ split.
2:{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 l3 Rows3 Snap3 Dom Byte(proj2(proj2(Yt1 chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf)))). }
split;[exact(proj1(Yt1 chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))|].
split;[|exact(YgJz ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache)].
exact(Yfe0 chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3). }
pose proof(Yfe0 chg u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(YgJz ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxW u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "c")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Yt1 chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Ycg h u4 u5 bs tx Snap4(YiS3 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
pose proof(YgK9 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(YgJo u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")floor kbuf address lo items M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxw ext)=Some([(strlit "addr",One)],(YB8 ext,YR7 ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(Yxw ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yin(Yxw ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Transport last l3 Ft).
pose proof(YjV u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YB8 ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YcW u5 en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows5).
pose proof(Yp8 u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Both:(Ya6 z ev rec/\Rows z/\C z) /\Qda.account_snapshot en z bs tx).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body ltac:(lia)RowsE Cen).
- pose proof(YiR6 input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge(proj1(proj2(proj2(proj2 Ben)))) (ev+n2w 240)%w(or_introl(or_intror(conj Hi Fit)))Kaddr)as Sz.
split;[|exact Sz].
assert(Key:Yec en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygl en bs tx _(YdY u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
split.
2:{ exact(YiS5 input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Body ltac:(lia)Work Sponge _(or_introl(conj Kp Kb))Kaddr(proj2 Cen) (proj1 Cen)). }
exact(YgJf input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge Before After _ Kp Kb Kaddr RowsE). }
destruct Both as(HZ&Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(YiC z u6 ev rec eq_refl(proj1 HZ))as St6.
split.
2:{
pose proof(Ycg h en z bs tx(Yd3 h u5 en bs tx eq_refl Snap5)Sz)as Pass.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
refine(Advance u6 last _(Yd3 h z u6 bs tx eq_refl Pass)Dom Byte(proj2(proj2(Yt1 T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf)))).
exact(YcW z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ))). }
split;[exact(proj1(Yt1 T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf))|].
split.
2:{ exact(YgJz ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf(Yp8 z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl(proj2(proj2 HZ)))). }
exact(Yfe0 T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct(path_mapped _ _ _ _ Ms Next)Fr(YiC z u6 ev rec eq_refl(proj1 HZ))Tail Lf Before After(YcW z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ)))).
Qed.
End QcU7.
Module QcU8.
Import QgS QOR QcTg Qda QaC QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qez Qbf QaD QbVx QPE QFt QbNi QT QU Qbc Qd8 Qvk Qbj QQv QaE QtX QQ QcW Qax Qac QbJ Qaj Q9J Q6h QN Qay Qak Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Theorem YiS7 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ret:let buf:=YD bs in YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Yf5 s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Qda.account_snapshot s t bs tx.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(_& (_&_&_&_&_& (hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
assert(Interval:forall x y:state 64 F,YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->memaddrs y=memaddrs x ->be y=be x -> (forall p,w2n p+8<=w2n buf \/w2n buf+64<=w2n p ->memory y p=memory x p) ->Qda.account_snapshot x y bs tx).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Dom Byte K.
refine(Y3u x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _).
intros p _ _ _ Safe;exact(K p(Safe Lo Hi)). }
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Interval s t Prefix D B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:YbK en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{ refine(Yzk s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:Yf5 en tx buf)by(apply(Yw0 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(YDR entry z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Lo Hi After Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around(YcW en entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Pre))as Ck.
assert(Centry:Yf5 entry tx buf)by(exact(Yw0 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZZ entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Yf5 u tx buf)by(exact(Yw0 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YgJk u mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items buf Mu After(YcW z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(Ycg s mid t bs tx _(Interval mid t Imid D B(fun c _=>f_equal(fun m=>m c)(f_equal fst All)))).
pose proof Ck as(_& (_&_&_&_&_&RM&_) &_).
refine(Ycg s u mid bs tx _(YiR1 u mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8) "k" buf(QgS.Ycr z u _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)ltac:(cbn;auto 8)Mu Key Write)).
refine(Yd3 s z u bs tx eq_refl _).
refine(Ycg s en z bs tx(Interval s en Prefix De Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before)))_).
destruct(evaluate_invariants _ _ _ _ Make)as(Dom&_&Byte&_).
refine(Interval en z Pre Dom Byte _).
intros p Gap;apply Around;lia.
Qed.
End QcU8.
Module Q4S.
Import QS4 QcU8 Qda.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr QbVy QbVt QbYV QYy QbW9 Qb3 QFt Qat QT QU QbI3 Qan Qvk QaF Qah QSv QRR QaE Qgy QOQ QtX QQ QbO Qa9 Qac Qai QJ Qb0 Qeq QgS Qab QcU6 QcRl QY QaL QN QG Qay Qak.
Open Scope N_scope.
Import QlU Qkf Qau.
Section TrackCache.
Context(cacheTag:Ygv).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiS8 input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target ws row kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbK ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ya5 start ws ->Yo1 ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->Yo1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first/\ YbK ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Qda.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run Work Pc.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb1 en bs tx)by exact(YdY ex en _ _ eq_refl Idx).
assert(Key:Yec en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YLw true ex en tx target eq_refl A)(YEO ex en bs target eq_refl B)). }
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached Yz sys(Yh guestFn_get_account)en).
{ eapply reached_trans;[exact Visit|rewrite Sh;exact In]. }
pose proof(Yp8 ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pc)as Cen.
pose proof(YiS5 input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target(or_introl(conj Kp Kb))Kaddr(proj2 Cen)(proj1 Cen))as PlaceZ.
pose proof(YgJf input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge Before After target Kp Kb Kaddr(YcW ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Yf5 en2 tx(YD bs))by exact(YjB u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcW z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
split.
{ pose proof(YgKD en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(Yp8 z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl PlaceZ)C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Place2.
refine(Yp8 z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first _ Place2).
exact(eq_trans Ft1(eq_trans Ft2 Final)). }
split.
2:{
pose proof(Y3n input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge RMen target(or_introl(conj Kp Kb))Kaddr)as Sacc.
pose proof(YiS7 en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcW z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)C2(proj1 Order)Gap After Me2 Sk Body2)as Scode.
refine(Ycg ex en ef bs tx(Yd3 ex ex en bs tx eq_refl(Yji ex bs tx))_).
refine(Ycg en en2 ef bs tx(Yd3 en z en2 bs tx eq_refl Sacc)_).
exact(Yd3 en2 z2 ef bs tx(eq_trans Ft1(eq_trans Ft2 Final))Scode). }
apply(YcW last1 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft1).
apply(YcW last2 last1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft2).
exact(YcW u2 last2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Final(YcW z2 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Cache2)).
Qed.
Lemma YiS9 input ctxt s0 k lower sys ex ef v bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->YLs ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ydh cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycc ex ef bs tx msg fence first/\ Ydh cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Gap After Work(key&Floor&Order& (RM&Cache&Idx) &Addr&Lookup)Run(RT&item&address&inner&Pc&Gaps&Loc&High&Rows&Sep).
assert(Keep:Ycc ex ef bs tx msg fence first).
{ intros own R;exact(proj1(YiKv X input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key D(reached_trans _ _ _ _ _ _ Sys Visit)U P Time Floor RM Cache Idx Order Addr Lookup Run own R)). }
split;[exact Keep|].
destruct(YiS8 input ctxt s0 k sys ex ef v lower first(n2w 0)address(Yrz tx cacheTag)inner bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key ws item kb D Sys Visit U P Time Floor Gap After Rows RM Cache Idx Order Addr Lookup Run Work Pc)as(Post&Next&Snap).
split;[split;[exact(Keep X RT)|]|exact Snap].
exists item,address,inner;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End TrackCache.
End Q4S.
Module QcU9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QYy Qat QT QU Qan Qvk QaF QaE QtX Qa9 Qai QJ Qb0 Qeq Q4S Qda QaL QN QG Qay Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiSA input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target ws row kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbK ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ya5 start ws ->Yo1 ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->Yo1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first/\ YbK ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Qda.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run Work Pc.
exact(YiS8 input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first target ws row kb D Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr(or_introl(conj High Fit))Run Work Pc).
Qed.
End QcU9.
Module QcUA.
Import QKH Q3x Qda QOR QaC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbI5 QZY QYV QbI6 QPE Qyx QYy QbW7 QFt QbW1 QbI0 QrA Qat QfK QZ QU Qaw Qvk QcT QbI Qah Qql QaE QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai QJ Qab Qbl QY QN QG Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiSB input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let Place:=fun x=>Yo1 x ws item kb bs pl rows n bo arr tx log builder msg fence first in Place h ->YbK h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Qda.account_snapshot h t bs tx/\Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Place t \/YAU(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,Qda.account_snapshot h u bs tx/\reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YbK u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Place u/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Before After Place Init Rows Run0 Good Low.
set(Floors:=fun x:state 64 HostMemory=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
set(Snap:=fun x=>Qda.account_snapshot h x bs tx).
assert(Advance:forall x y,Floors x ->Snap x ->memaddrs y=memaddrs x ->be y=be x -> (forall cell,w2n cell+8<=scratchStart ->memory y cell=memory x cell) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Ycg h x y bs tx Prior(Y3u x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros cell _ End _ _;exact(W cell End). }
assert(Op:forall x y,Floors x ->Snap x ->YlP x y ->Snap y).
{ intros x y R X(_&D0&B0&W);exact(Advance x y R X D0 B0 W). }
pose proof(Yji h bs tx)as Start.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Operand:forall x y,YlP x y ->Place x ->Place y).
{ intros x y(G&Dom&Byte&Keep) (Placed&Cache).
split.
- apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros ptr _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia.
- refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);intros;now rewrite G. }
destruct(YfeU h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact(Op h t Rows Start H)|];split;[exact Done|];split;[exact(Yzk h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|exact(Operand h t H Init)]. }
pose proof(Operand h u3 H3 Init)as Cache3.
pose proof(Yzk h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(Ch:Yel(effect_function YcP 2)Yfj=true/\ keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
pose proof(Op h u3 Rows Start H3)as Snap3.
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Yd3 h l3 t bs tx F3(Advance u3 l3 Rows3 Snap3 Dom Byte(proj2(proj2(Yt1 Yfj u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))))). }
split.
2:{ split.
{ exact(YcW l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3(Yfe0 Yfj u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3)). }
{ exact(Yp8 l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3(YgJz ws item kb bs pl rows n bo arr tx log builder msg fence first Yfj u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Cache3)). } }
apply(Ygr h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YP0 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfj 2 _ Cc M3 B3 E Lf). }
pose proof(Yfe0 Yfj u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(YgJz ws item kb bs pl rows n bo arr tx log builder msg fence first Yfj u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Cache3)as Cache4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first Yfj 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfer u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "acc")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgJo u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")floor kbuf address lo items M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof(YgK9 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")ws item kb M4(conj N(conj I4(conj LF4(proj2 IS4))))Cache4 A4 C4 E5)as Cache5.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfj u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Yt1 Yfj u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Ycg h u4 u5 bs tx Snap4(YiS3 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
exists u5,l3,aa,ak;split;[exact Snap5|];split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
exact(conj Cache5(conj A5(conj R5 F3))).
Qed.
End QcUA.
Module QcUB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QYV Q8K QbWS QPE QqN QrA QfK QZ QT QmF QbIC Qaa Qao QbI QaU Qbm QsP QQ QbF Qfd Qac Qcp Qaq QJ QbD Qaj QN QkG QdY Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Variable Q:state 64 F->Prop.
Hypothesis Keep:forall x y,YlP x y ->Q x ->Q y.
Hypothesis Pc:forall x y r,Yel(effect_function YcP 3)copy_pc=true ->mapped x ->YH ev ->Ya6 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaZ r ->Q x ->Q y.
Definition YiSC(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Q x.
Lemma YiSD(x z:state 64 F)args p ls rt r:panSem.code x=Yi ->YiSC x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiSC z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk2 _(YkB 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNZ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yfo x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yfeu x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(Yjm x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold Ynv in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Keep x z(conj G(conj D(conj B Low)))Cell).
Qed.
Lemma YiSE(x z:state 64 F)r:mapped x ->YiSC x -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->YiSC z.
Proof.
intros M B Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=YiSC).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YVP h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yed s t ev E Fp)(Keep s t(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(YiSD u y args p ls rt o(proj1(path_mapped _ _ _ _ M At)) (conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yu9 copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yel(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Yt5 y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ys7 copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Pc y z r CheckPC My Fr(proj1(proj1(proj1 I)))R Lf K).
Qed.
End Window.
End QcUB.
Module QcUC.
Import Qda QOR QaC QzK Qir QKH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR BBCopy Qjr QYV QbIB Q3V QbT1 QbT6 QbT7 Q8K QbYp QPE QYy QbWM QFt Qat QfK QZ QT QU QkL Qoo QiP QWe Qan Qvk QaF Qaa Qao QbI Qah QaE QaU Qbm Qkt Q1l QQ QbO Qa9 QbF Qfd Qac Qai Qcp Qaq QJ Qb0 Qaj QcUA QcUB QcU9 Qbl QY QN QG QdY Qay Qak Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiSF input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start Yz sys ->reached Yz sys fb h ->Yem h ->Yal bs tx ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->let Rows:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let Place:=fun x=>Yo1 x ws item kb bs pl rows n bo arr tx log builder msg fence first in Rows h ->Place h ->(Ya6 t ev rec/\Rows t/\Place t) /\Qda.account_snapshot h t bs tx.
Proof.
intros D start fb Sys At Ready Order Buf Bh Sponge U P KeyGap After Work Run Good Low Rows Place Init Cache.
set(Snap:=fun x=>Qda.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x -> (forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Ycg h x y bs tx Prior(Y3u x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YiSB input ctxt s0 k Yun h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D Root Buf Bh U P Before After Cache Init Run Good Low)as[(SnapT&Done)|(Warm&x&last&a1&b1&SnapX&S&M&Bf&Ba&Bx&RowsX&CacheX&Addr&Rx&F)].
{ split;[|exact SnapT];exact(conj(proj1(proj1(proj1(proj1(proj2(proj1 Done))))))(proj2 Done)). }
unfold Yun in S,Rx.
destruct(YlA _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgCw x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YAx x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgKa start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
pose proof(YgKT start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(Y41 start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygr h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yed y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yit _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YfeK input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgQt input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi34 input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YAU fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
destruct(YiSA input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb D Sys(reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge KeyGap After(YcW y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body Work(Yp8 y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY))as(CacheZ&RowsZ&Sc).
assert(Sy:Snap y).
{ set(ue:=set_locals ls0(dec_clock x))in*.
assert(ReachedExp:reached QG.entry_call start Ydb ue).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ysz start ue C ReachedExp)as(amount&Arg&Small).
destruct(Yqm ue y ev rec amount rv M Fr Gap Ba Bf(proj1(proj1(proj1(proj2 Bx))))Arg Small Eval)as(_&_&_&_&_&LowY).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
exact(Advance x y RowsX SnapX Dom Byte LowY). }
pose proof(Ycg h en z bs tx(Yd3 h y en bs tx Frame Sy)Sc)as Sz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9l h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(YgDS h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
set(Qp:=fun st=>Rows st/\Place st/\Snap st).
assert(Keep:forall x y,YlP x y ->Qp x ->Qp y).
{ intros x0 y0 H(R0&P0&S0);split.
- exact(Yzk x0 y0 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H R0).
- destruct H as(G&Dom&Byte&K).
split;[|exact(Advance x0 y0 R0 S0 Dom Byte K)].
refine(YgKS ws item kb bs pl rows n bo arr tx log builder msg fence first x0 y0 _ _ Dom Byte K P0);intros;now rewrite G. }
assert(Pc:forall x y r,Yel(effect_function YcP 3)copy_pc=true ->mapped x ->YH ev ->Ya6 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaZ r ->Qp x ->Qp y).
{ intros x0 y0 r1 C1 M1 F1 St E1 L1(R1&P1&S1);split.
- exact(Yfe0 copy_pc x0 y0 ev rec 3 r1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items C1 M1 F1 St E1 L1 Before After R1).
- split.
2:{ destruct(evaluate_invariants _ _ _ _ E1)as(Dom&_&Byte&_).
exact(Advance x0 y0 R1 S1 Dom Byte(proj2(proj2(Yt1 copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1)))). }
exact(YgJz ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1 P1). }
destruct(YiSE h root stack ev rec tail l bs tx msg fence first N Qp Keep Pc u fin r(path_mapped _ _ _ _ Mh Next) (conj(YjV z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz(conj(YcW z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ) (conj(Yp8 z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(Yd3 h z u bs tx eq_refl Sz)))))Span Tail Good)as(Last&_&Rf0&Pf0&Sf0).
pose proof(eq_trans F Ft)as EndFrame.
split;[|exact(Yd3 h fin t bs tx EndFrame Sf0)].
split;[exact(YiC fin t ev rec(f_equal(@Yx _)EndFrame)(proj1(proj1(proj1 Last))))|].
exact(conj(YcW fin t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After EndFrame Rf0) (Yp8 fin t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame Pf0)).
Qed.
End QcUC.
Module QcUD.
Import QcU5 Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import Qjr QYy QbNG QbVq QbT0 QFt QT Qfb QWe Qd5 Qan Qvk QaF Qaa Qah QaE QaU QdI QQ QbO Qa9 QbF Qbd Qe8 Qac Qai Qcp QJ Qb0 Qab QcU7 QcU9 QeK QY QN QJV QG Qay Qad.
Import BBCopy QbI QaG QcUC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Theorem YiSG input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yem s) ->Yad s ev ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->let Rows:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let C:=fun x=>Yo1 x ws item kb bs pl rows n bo arr tx log builder msg fence first in Rows s ->C s ->(Rows t/\C t) /\(Qda.account_snapshot s t bs tx).
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcS s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In op YB2)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Branch:forall h y r,reached Yz s(Yh(YuK op))h ->Yl h=Yl s ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r -> (Ya6 y ev rec/\Rows y/\C y) /\(Qda.account_snapshot h y bs tx)).
2:{ pose(Q:=fun y=>dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first y).
assert(Return:Rows t/\Q t/\Ya6 t ev rec).
{ refine(Yfuv Q(fun x y Frame W P0=>YiRz s bs pl rows n bo arr tx log builder msg fence first x y Frame W P0)Yz s s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte(reached_root _ _)Fetch Ms Fr Gap Lo Before After _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H&Ry&_) &Snap).
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(conj Ry(conj _ H)).
exact(conj RM(Ycg s h y bs tx(Yd3 s s h bs tx E(Yji s bs tx))Snap)). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YgJZ Yz s s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first Byte(reached_root _ _)Fetch Ms Fr Lo Gap _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H&_&Cy) &_);exact(conj H Cy). }
intros h y r Site Eq Run Good.
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Call Run)as Sub.
assert(Ty:lower<=clock y)by lia.
pose proof(Yp8 s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Pc)as Ch0.
pose proof(YcW s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Rh.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
destruct Kind as[Kind| ->].
2:{ pose proof(Ready0 eq_refl)as Ready.
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(ReadyH:Yem h).
{ intros child A;change(Yzc(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YE(Yl s)child);rewrite<-Eq;exact A. }
exact(YiSF input ctxt s0 k s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D At Site ReadyH Order BufH Bh Floor U V GapKey After Work Run Good Ty Rh Ch0). }
destruct Kind as[->|[->| ->]].
- exact(YiS6 input ctxt s0 k _ YCb Ykl false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D op_balance_shape(proj1 account_tails_checked)Yzw At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- exact(YiS6 input ctxt s0 k _ Qjr.hash_tail Ykl false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D op_extcodehash_shape(proj2 account_tails_checked)Yzw At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- refine(YiS6 input ctxt s0 k _ size_tail YBa true s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)At Site Work Bh Floor U V Run Good Ty Before After _ Rh Ch0).
intros _ en z v aa ak AtCode Arena Ben Addr Body Low RowsEn CacheEn.
pose proof Ben as(_&Jen&_& (RM&CacheCode&Idx) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(YfeK input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D(QY.reached_trans _ _ _ _ _ _ At AtCode)U V Low Floor N Jen RM CacheCode Idx Order Addr Hi Fit Body)as Jz.
destruct(YiSA input ctxt s0 k s en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb D At AtCode U V Low Floor GapKey After RowsEn RM CacheCode Idx Order Addr Hi Fit Body Work CacheEn)as(Cz&Rz&SnapZ).
exact(conj(conj(proj1(proj1(proj1 Jz)))(conj Rz Cz))SnapZ).
Qed.
Theorem YiSH input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yem s) ->Yad s ev ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->let Rows:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let C:=fun x=>Yo1 x ws item kb bs pl rows n bo arr tx log builder msg fence first in Rows s ->C s ->Rows t/\C t.
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
exact(proj1(YiSG input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items D Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Init Pc)).
Qed.
End QcUD.
Module QcUE.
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
Import extra.
Import Qhr Qlt QcC Qhb Qfk Qat Qja Qd5 Qan Qvk QaF QaG Qah QaE QQ QbF Qji Qai QJ QcUD QeG QYA Qgz QvL QeK QN QG.
Import BBCopy QbI.
Import Qnn QcTR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiSI input ctxt s0 k lower op s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s -> ((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yem s) ->Yad s ev ->w2n YG<=w2n bs ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yme s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->lower<=clock t ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Yfk s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK t p b len ->YcK s p b len) ->YfX bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yqr s t.
Proof.
intros D start U P Site Kind Ready Buf Sponge(e&rr&aa&ak&_&_&_&L)Core Journal After Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Order&ws&item&_&Work&_&_&Place&Cache&_).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yhc s _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Step:forall address lo items,YbK s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->YbK t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items/\ Ych t ws bs/\Yaz t ws item).
{ intros address lo items Prev.
destruct(YiSH input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak ws item kb first(n2w 0)address lo items D Kind Ready Buf Site U P Sponge Order Nest X Reserved0 Handles(proj2 L)Fetch Run Time GapKey After Work Prev(conj Place Cache))as(Post&Pl&Live&_).
exact(conj Post(conj Pl Live)). }
refine(YiQ1 s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_&_&_&address&lo&prior&_&Hist&Fl&_).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items&Prev&_).
destruct(Step address lo items Prev)as(_&Pl&Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QcUE.
Module QcUF.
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
Import Qmq Qfk QYy Qo5 Qat QDz Qvk QaE Qcv QeG QYA Qgz QeK Qar Qau Qae Qa7 Qnn QaQ QcTR.
Open Scope N_scope.
Theorem YiSJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:let builder:=BuilderKeyBuffer buf in YfX bs pl rows n bo arr tx log buf msg fence first s frames ->88<=w2n log ->w2n log+YP<=w2n tx ->Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first frames -> (exists owns,YZ s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcK s p b len ->owns b len/\w2n msg+176<=w2n b) -> (forall p r,List.In(p,r)frames ->forall b len,YcK t p b len ->YcK s p b len) -> (forall address lo inner,YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->Yt4 bs tx msg item -> (forall c k,YV item c k ->YU log YP c k) -> (forall r,List.In r inner ->Yau(YV item)r) ->YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner/\ exists post,Yo1 t ws post kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg post/\ forall hp,Yn s hp ->YoX hp item post) ->YfX bs pl rows n bo arr tx log buf msg fence first t frames/\Yqr s t.
Proof.
intros builder Head LowLog After(_&Live&_)Res Full Back Read.
destruct Head as((w&i&Gaps&_&OldCache&_) &Loc&High&address&lo&prior&Low&R&Fl&Apart).
destruct(live_cache_unique s ws item w i Live OldCache)as(-> & ->).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(Hp&_&_&_&Tx&Fence&Msg&Bound&_).
assert(Inner:forall r,List.In r inner ->Yau(YV item)r).
{ intros r I b len c k Part Seg.
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- exact(Apart hp r Hp Rq(Reg r I)b len c k(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Live Part)))))Seg).
- left;pose proof(Fl _(Reg r I))as Min.
pose proof(proj1(YJa s hp r c k Rq Seg));lia. }
destruct(Read address lo inner Prev Gaps(Loc ws item Live)Inner)as((nextP& (rn&Data) &Floor) &post& (Placed&Cache) &NewGaps&Step).
pose proof(proj1 Cache)as Curr.
pose proof(Step hp Hp)as Grow.
split;[|exact(YiPz s t ws item post Live Curr Step)].
split;[exists ws,post;exact(conj NewGaps(conj Placed(conj Curr(YFS t ws post kb bs pl rows n bo arr tx log builder msg fence first Cache))))|].
split.
{ intros w q Now;destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
exact(Grow log YP LowLog ltac:(vm_compute;congruence)ltac:(lia) (Loc ws item Live)). }
split.
{ intros _ w q Now p r I b len Rel d size S Above.
destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
pose proof(Back p r I b len Rel)as Prev0.
pose proof Full as(owns& (h&os&fs&hot&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B) &Areas).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Areas p r I b len Prev0)as(Own&Hi).
destruct(B b len Own)as(Lb&Sz&EndB).
refine(Grow b len Lb ltac:(lia)EndB _ d size S).
intros c k Part.
destruct(Gaps c k Part)as(_&_& [Top|Below]).
- exact(High Res ws item Live p r I b len Prev0 c k Part Top).
- right;lia. }
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YDQ t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Ya8 t top h q r Q Ready Eq);subst q.
pose proof(proj1(YDQ s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(_&p0&v&Hit&Rel)|(Above&w&it&Now&S)].
- exact(Apart hp r Hp Rq(Reg r I)b len c k(or_introl(conj Res(ex_intro _ p0(ex_intro _ v(conj Hit(Back p0 v Hit b len Rel))))))Seg).
- destruct(live_cache_unique t ws post w it Curr Now)as(-> & ->).
destruct(YJa s hp r c k Rq Seg)as(Lc&WidthC&BoundC).
pose proof(Fl _(Reg r I))as Min.
assert(Sep:forall d size,YV item d size ->YU c k d size).
{ intros d size Part;destruct(Inner r I d size c k Part Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)BoundC Sep b len S);[right|left];assumption.
Qed.
End QcUF.
Module QcUG.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QeR QbNl QjN QfK QT QsB QCy Qao QaU Qbm QQ Qfd Qac Qkz Qcp Qaq QJ Qab QN SiteTracker.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.
Lemma YiSK {F}(Q:state 64 F->Prop)(h t x z:state 64 F)ev rec site args body ls rt r v: (forall a b,Yl b=Yl a ->Q a ->Q b) -> (forall stmt a b o,Yel(effect_function YcP 5)stmt=true ->mapped a ->YH ev ->Ya6 a ev rec ->evaluate(stmt,a)=(o,b) ->YaZ o ->Q a ->Q b) ->mapped h ->YH ev ->Ya6 z ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Q z ->Q t.
Proof.
intros Frame Stack M Fr St Run Good At Here En Body PostZ.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(YI _ _ _ _ Body Mx)as Mz.
destruct(YuB Yfw2(strlit "get_storage") (Yh guestFn_op_sload)Yfw3 h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold Yfw3 in Rest.
apply Yf9 in Rest;destruct Rest as[[-> ->]|(p&l&ty&w&u&_&_&_&_&Later)].
2:{ exfalso;refine(YkS _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(Yfw3,mid))as[out last]eqn:Exit.
destruct(Ykm _ _ _ _ _ Prefix out last Exit)as(end_&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
cbn[YN]in Here;destruct Here as(_&Ha);subst args.
destruct En as(vs&Args&Look&Left).
unfold Yfw3 in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_&&_)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in*;set(entry:=s)in*end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as<- <-.
refine(Frame y t Same(Stack tail entry y result ltac:(vm_compute;reflexivity)Mz Fr St Post _(Frame z entry eq_refl PostZ))).
destruct result;[exact Good|contradiction].
- injection Exit as<- <-;destruct Good.
Qed.
End QcUG.
Module QcUH.
Import QaT Qda QOR QaC QKH.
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
Import QYy QFt QT Qvk Qao QaE QaU QQ Qcp Qaq QJ QcUG QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiSL {F}(h t x z:state 64 F)ev rec site args body ls rt r v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address low inner:let Rows:=fun st=>YbK st bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner in let Place:=fun st=>Yo1 st ws next kb bs pl rows n bo arr tx log builder msg fence first in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->YH ev ->Ya6 z ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Rows z ->Place z ->Rows t/\Place t/\Qda.account_snapshot z t bs tx.
Proof.
intros Rows Place B L M Fr St Run Good At Here En Body R P.
refine(YiSK(fun st=>Rows st/\Place st/\Qda.account_snapshot z st bs tx)h t x z ev rec site args body ls rt r v _ _ M Fr St Run Good At Here En Body(conj R(conj P(Yji z bs tx)))).
- intros a b Eq(A&C&Snap);split.
+exact(YcW a b bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Eq A).
+split;[|exact(Yd3 z a b bs tx Eq Snap)].
exact(Yp8 a b ws next kb bs pl rows n bo arr tx log builder msg fence first Eq C).
- intros stmt a b o Check Map Frame Stack E Flow(A&C&Snap);split.
+exact(Yfe0 stmt a b ev rec 5 o bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner Check Map Frame Stack E Flow B L A).
+split.
2:{ pose proof A as(_& (_&_&_&_&_&RM&_) &_).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
refine(Ycg z a b bs tx Snap(Y3u a b bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D Byte _)).
intros p _ End _ _;exact(proj2(proj2(Yt1 stmt a b ev rec 5 o Check Map Frame Stack E Flow))p End). }
exact(YgJz ws next kb bs pl rows n bo arr tx log builder msg fence first stmt a b ev rec 5 o Check Map Frame Stack E Flow C).
Qed.
End QcUH.
Module QcUI.
Import QaT QcTf Qda QOR QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Qjn Qhb Qyx QbhK QbhN QFt QbNi Qr2 QbNr QbNp Qi5 Qb1 QT Qvk Qao QaE QQ Qa9 Qab QN Qar Qay Qbx Qae Qb3 QjQ QbhA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Lemma YiSM {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb prior kbuf address lo items:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfp c fl ev a b ->Ybi c ev msg ->Yal bs tx ->YbQ c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n ws ->Ych c ws bs ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbK c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Qda.account_snapshot c t bs tx/\YbK t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\ YbQ t ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Ych t ws bs/\(Ygg c tx ->Ygg t tx) /\ Ycc c t bs tx msg fence first/\ (forall addr,Yg6 c bs addr ->Yg6 t bs addr) /\ forall h,Yn c h ->exists top,Yn t top/\w2n h<=w2n top.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run.
destruct(YglX c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb M Fr Ev Sk Car Links Order Prefix Run)as((e&u&hp&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&E) &Records&_&_&Read&Post).
pose proof(YDR c e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items(proj1 Order)Gap After G D B W Rows)as Re.
split.
{ pose proof Re as(_& (_&_&_&_&_&Te&_) &_).
pose proof Rows as(_& (_&_&_&_&_&Tc&_) &_).
refine(Yd3 c u t bs tx E _).
refine(Ycg c e u bs tx _ _).
- refine(Y3u c e bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Tc(fun _ _ R=>R)D B _).
intros p _ _ _ Safe;apply W;specialize(Safe(proj1 Order)Gap);lia.
- refine(YiQz e u bs pl rows n bo arr tx log builder msg fence first true(Build_record_table 160 52 56 4)_ rv Te(or_intror(or_introl eq_refl))Slot Me T _).
left;exists(YD bs),(n2w 1);auto. }
split.
{ exact(YcW u t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E(YfwF e u bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp(YD bs) (n2w 1)rv Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
pose proof Re as(_& (_&_&_&_&_&Tables&_) &_).
destruct(YfwB e u bs tx msg fence first b hp _ _ rv(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Me Tables(or_intror Slot)Tr H(or_intror Q)T K V Body)as(_&Keep&_&top&Ptr&Grow).
refine(conj Post(conj _(conj(proj2 Records)(conj _(conj Read _))))).
- refine(Yhn c t ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place _).
intros x L U;change(memory(Yl t)x=memory c x);rewrite E;change(memory u x=memory c x).
rewrite(Keep(n2w 88)(w2n bs+80-88)x ltac:(left;left;do 5 right;auto)ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia)).
apply W;left;destruct Order;lia.
- pose proof Rows as(_& (_&_&_&_&_&Base&_) &_).
refine(Yfa c e t bs tx msg fence first(YJB c e kb bs pl rows n bo arr tx log builder msg fence first Base K88 Fit Order G D B(fun ptr _ _ Safe=>W ptr Safe))_).
refine(Yfa e u t bs tx msg fence first _(Ya3 u t bs tx msg fence first E)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM e bs tx msg fence first base X Tables RX)as Joined.
apply(YdZ u bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(YfwB e u bs tx msg fence first b hp _ _ rv Ow ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity)Me Joined(or_intror Slot)Tr H(or_intror Q)T K V Body)).
- intros h Hp;unfold Yn in H,Hp;rewrite G,Hp in H;injection H as<-.
exists top;split;[change(Yn(Yl t)top);now rewrite E|exact Grow].
Qed.
End QcUI.
Module QcUJ.
Import QaT Qda QOR QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFe QLn QbNm Qyx QYy QbhK QbhN QbIP QbIQ QFt QbNi QbIR Qr2 QT Qxm Qww Qvk Qao Qhq QaE QaU QqW Qkt QcJe QdI QQ Qa9 Qbb QfH Qac QdH Qaq QJ QcUI QN SiteTracker Qay Qbx Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Definition YiSN {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr(base:word 64):=YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\ Yo1 x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Ygg x tx/\Yg6 x bs addr/\exists hp,Yn x hp/\w2n base<=w2n hp.
Theorem YiSO {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r ws cache prior kbuf address lo items addr base:let P:=fun u=>YiSN u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->Yhxr f=true ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->qbb h ev rec x ->P x ->f<>strlit "get_storage" ->P z/\Qda.account_snapshot x z bs tx.
Proof.
intros P Floor Low Before Gap After M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank(Rows& (Place&Prefix) &Marks&Read&top&Ptr0&Le)Get.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yaa _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x -> (YdS x z(w2n kb)32 \/YdS x z(w2n(YD bs))52) ->P z/\Qda.account_snapshot x z bs tx).
{ intros G W.
destruct(Ygla x z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Prefix G D B(or_intror W))as(Keep&_&_&Key&Post).
split.
2:{ refine(Y3u x z bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ R=>R)D B _).
intros p Min _ _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe Lo Gap);lia. }
refine(conj _(conj(conj _ Post)(conj(proj2 Keep Marks)(conj(Key addr Read)_)))).
- destruct W as[Early|Block].
+exact(Y7o x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)Before After G D B Early Rows).
+exact(YDR x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Lo Gap After G D B Block Rows).
- apply(Yhn x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];lia.
- exists top;split;[unfold Yn;now rewrite G|exact Le]. }
unfold Yhxr in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Yxa guestFn_op_sload h x z site args body ls rt r kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeV f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
destruct(YLz(set_locals ls(dec_clock x))z v(YD bs)C Sx ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YwR)as ->.
pose proof(YVn h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfgA h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
destruct(YiSM c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb prior kbuf address lo items Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(YiU x c fl ev a' b' eq_refl Car)L Order(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Low(proj1(Yp8 x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl(conj Place Prefix)))K88 KB Before Gap After(YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)Body)as(Snap&Rz&Post&Pl&LinksZ&_&Key&Grow).
split.
2:{ exact(Ycg x c z bs tx(Yd3 x x c bs tx eq_refl(Yji x bs tx))Snap). }
destruct(Grow top Ptr0)as(stop&PtrZ&Ge).
refine(conj Rz(conj(conj Pl Post)(conj(LinksZ(proj2(YgP x c tx msg eq_refl)Marks))(conj(Key addr(Yii x c bs addr eq_refl Read))_)))).
exists stop;exact(conj PtrZ(N.le_trans _ _ _ Le Ge)).
+contradiction Get;reflexivity.
Qed.
End QcUJ.
Module QcUK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QZY QLn Qyx QFt QZ Qvk Qaa QaE QcUJ QjI Qb5T QN Qar Qds Qae Qfj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Lemma YiSP {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base:let P:=fun u=>YiSN u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall k,List.In k YmO ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") -> (forall k,List.In k rollback_counter_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->memaddrs z=memaddrs x ->be z=be x -> (forall a,w2n a+8<=scratchStart ->memory z a=memory x a) ->P x ->P z.
Proof.
intros P Before After Keys Ws Counters Dom Byte LowW(Rx& (Place&Cx) &Marks&Read&start&Init&Le).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Hp&A&Lim&BT&TF&FM&MF&FH&_).
assert(Ptr:forall hp,Yn x hp ->Yn z hp)by(intros p H;unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(Rz:YbK z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items).
{ refine(Yxr x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ Counters Before After).
constructor;[exact Hp|exact(Ptr _ Hp)|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros q End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
change(w2n top<=scratchStart)in Lim.
refine(conj Rz(conj(conj _(YyK ws cache kb bs pl rows n bo arr tx log builder msg fence first x z Keys Ws Dom Byte LowW Cx)) (conj _(conj _(ex_intro _ start(conj(Ptr start Init)Le)))))).
- apply(Yhn x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Cx Place).
intros;apply LowW;lia.
- refine(proj2(YgMO x z bs pl rows n bo arr tx log builder msg fence first top RM RMz Hp Dom Byte _)Marks).
intros;apply LowW;lia.
- destruct Read as(hp&q&H&Slot&Row&Size&Pos).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists top,q;refine(conj(Ptr top Hp)(conj _(conj _(conj Size Pos)))).
+split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite LowW;[exact(proj2 Slot)|]].
rewrite Yo by(pose proof(w2n_lt top);lia);lia.
+apply(YeM x z top q Row Dom Byte).
intros b len a Seg Point;apply LowW;pose proof(Yjf x top q b len Row Seg).
unfold YA in Point;lia.
Qed.
End QcUK.
Module QcUL.
Import QaT Qda QOR QaC QKH.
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
Import panLang.
Import QkO QYy QbIV QT Qa2 Qvk Qao QbO4 QaE QaU Qkt Qtp QcJe QdI QQ Qa9 QfH Qac QdH Qaq QJ QeG QcUH QcUJ QcUK Qo5 Qb5T QN SiteTracker QKH Qay Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5c=true.
Proof. vm_compute;reflexivity. Qed.
Definition YiSQ {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:=YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\ exists next,Yo1 x ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg next/\YoX base cache next.
Theorem YiSR {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base:let P:=fun x=>YiSN x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in let Post:=fun x=>YiSQ x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yt4 bs tx msg cache ->P h ->mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQJ h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->P x ->Post z/\Qda.account_snapshot x z bs tx) ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->Post t/\Qda.account_snapshot h t bs tx.
Proof.
intros P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
set(Snap:=fun x=>Qda.account_snapshot h x bs tx).
assert(Advance:forall x y:state 64 F,P x ->Snap x ->memaddrs y=memaddrs x ->be y=be x -> (forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(Rows&_)Prior Dom Byte W.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
refine(Ycg h x y bs tx Prior(Y3u x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
set(I:=fun x=>P x/\Snap x \/Post t/\Snap t).
assert(End:I t).
2:{ destruct End as[((R&Pl&_) &Finish)|Result];[|exact Result].
split;[|exact Finish].
split;[exact R|exists cache;split;[exact Pl|split;[exact Loc|]]].
intros ptr len _ _ _ Sep;exact Sep. }
refine(proj2(Yhxw I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(conj Init(Yji h bs tx)))Q Run Good)).
- intros x z E D B[(Prior&Path)|Result];[left|now right].
split.
2:{ refine(Advance x z Prior Path D B _);intros;now rewrite(f_equal fst E:memory z=memory x). }
refine(YiSP x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base Before After _ _ _ D B _ Prior).
all:try(intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YXn _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[(Prior&Path)|Result];[left|now right].
destruct(YEu _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[|exact(Advance x z Prior Path Dom Byte LowW)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YiSP x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base Before After _ _ _ Dom Byte LowW Prior).
+intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbL _ 7 f((proj1(forallb_forall _ _))stack_ws f(YCi f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbL key 7 f((proj1(forallb_forall _ _))Check f(YCi f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[(Prior&Path)|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yda _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeV(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YDn h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
destruct(Get x z site args body ls rt v At Here En Body Bank Prior)as((Rz&next&Pl&LocZ&Step) &ReadSnap).
destruct(YiSL h t x z ev rec site args body ls rt o v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address lo items Before After M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body Rz Pl)as(Rt&Pt&ExitSnap).
split;[|exact(Ycg h x t bs tx Path(Ycg x z t bs tx ReadSnap ExitSnap))].
split;[exact Rt|exists next;exact(conj Pt(conj LocZ Step))]. }
left;destruct(YiSO h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data&Step).
exact(conj Data(Ycg h x z bs tx Path Step)).
Qed.
End QcUL.
Module QcUM.
Import QaT Qda QOR QaC.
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
Import QhU QZY Qjn Qyx QYy QbNG QT Qag Qvk QaF Qao QaE QaU QQ Qbd Qcp QJ Qab QeG QcUL Qo5 QN Qds.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem YiSS(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:let Post:=fun x=>YiSQ x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in eval s Yar=Some(ValWord(n2w 84)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbQ s ws cache kb bs pl rows n bo arr tx log builder msg fence first -> (forall h y r,reached Yz s(Yh guestFn_op_sload)h ->Yl h=Yl s ->evaluate(Yh guestFn_op_sload,h)=(r,y) ->Yah r -> (Post y/\Qda.account_snapshot h y bs tx) /\Ya6 y ev rec) ->evaluate(Yz,s)=(None,t) ->Post t/\Qda.account_snapshot s t bs tx.
Proof.
intros Post Fetch Ms Fr Gap Low Before After Prefix Handler Run.
set(End:=exists next,Yo1 t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg next/\YoX base cache next).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmO ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->End/\Qda.account_snapshot s t bs tx).
assert(KeepQ:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H.
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbK t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\Q t/\Ya6 t ev rec).
2:{ destruct Result as(Rt&Qt&_);destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(En&Snap);exact(conj(conj Rt En)Snap). }
refine(Yfuv Q KeepQ Yz s s t ev rec 84 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ltac:(cbn;auto 9) (reached_root _ _)Fetch Ms Fr Gap Low Before After _ Run).
intros h y r Body Eq Eval Good.
destruct(Handler h y r Body Eq Eval Good)as(((Ry&next& (Py&Cy) &Gaps&Step) &Snap) &Sy).
split;[exact Ry|split;[|exact Sy]].
intros Dm Byte Keys Words.
split.
2:{ pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(Ycg s h t bs tx(Yd3 s s h bs tx Eq(Yji s bs tx))_).
refine(Ycg h y t bs tx Snap(Y3u y t bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dm Byte _)).
intros p _ Last _ _;exact(Words p Last). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
exists next;split;[split|exact(conj Gaps Step)].
- apply(Yhn y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
- exact(YyK ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QcUM.
Module QcUN.
Import QaT QcTg Qda QOR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qez QaC QhH QbNu QFe Qjn Qhb QbZo Qyx QbhK QbNi QbFO Qr2 QbFM QT QEa QU Qbc Qd8 FirstDirectRows Qww Qvk Qhq QaE QQ Qa9 Qbb Qab QcKr QcKs QN Qar SiteTracker Qay Qbx QHD QbAE Qae Qaz.
Import Qb3 QjQ QbhA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem storage_read_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb prior kbuf address floor items:88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbK c bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items ->88<=w2n ws ->Ych c ws bs ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Ygg c tx ->YbQ c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yg6 c bs addr ->evaluate(YfU,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfU c YCw mid/\ evaluate(YCw,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\ Ya mid(strlit "addr")addr/\Yg6 mid bs addr/\ YbQ mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Ych mid ws bs/\ YbK mid bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items/\ Qda.account_snapshot c mid bs tx/\Ycc c mid bs tx msg fence first/\ forall hp,Yn c hp ->exists top,Yn mid top/\w2n hp<=w2n top.
Proof.
intros Low Room Gap After Rows WS Place M Addr Sk Order Links Cache Key Run.
pose proof Rows as(_& (_&_&_&_&_&Rc0&_) &_).
pose proof(proj1 M)as C.
cbn[YfU Yh guestFn_get_storage body]in Run.
destruct(Yxj YfU c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YB3)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFw c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjL c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(Yhd c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHs c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yhd z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YglR c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yii c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
split;[exact(YglT x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs)Rx(Yii z1 x1 bs addr eq_refl Kz)Mx(YaT _ _ _)Mark)|].
pose proof(YgT1 c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y4W c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(Yi2C x1 mid bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaT _ _ _)Mark)as(_&Hold&Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:YdS c x1(w2n(YD bs))52)by exact U1.
split.
+refine(Yhn c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
*apply Buf;left;destruct Order;lia.
+split.
*exact(Yi2D x1 mid bs pl rows n bo arr tx log builder msg fence first prior kbuf address floor items Mx After Order(proj1 Lx) (YDR c x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaT _ _ _)Mark).
*split.
1:{ refine(Ycg c x1 mid bs tx _(YiR1 x1 mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 24 52 56 32) "k" (YD bs)Rx ltac:(cbn;auto 8)Mx(YaT _ _ _)Mark)).
refine(Y3u c x1 bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Rc0(fun _ _ W=>W)D1 B1 _).
intros p _ _ _ Safe;apply Buf;specialize(Safe(proj1 Order)Gap);lia. }
split.
2:{ intros hp Hp.
destruct(proj1 Cache)as(h&H&A&Lim&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Hx:Yn x1 hp)by(unfold Yn;change(globals x1)with(globals z1);rewrite G1;exact Hp).
destruct(Yf65(Yd5 24 "k")x1 mid hp None ltac:(vm_compute;reflexivity)Mx Hx A Lim Mark Logic.I)as(top&Ptr&_&Grow&_).
exists top;exact(conj Ptr Grow). }
refine(Yfa c x1 mid bs tx msg fence first(YJB c x1 kb bs pl rows n bo arr tx log builder msg fence first Rc0 Low Room Order G1 D1 B1(fun a _ _ W=>U1 a W))_).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM x1 bs tx msg fence first base X Rx RX)as Joined.
apply(YdZ mid bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(Yi2C x1 mid bs tx msg fence first Ow ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity)Mx Joined(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) (proj1 Lx)Order(YaT _ _ _)Mark)).
Qed.
End QcUN.
Module QcUO.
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
Import Qau Qar Qct Qae Qad QU QQ QN QT Qft Qg9 Qa7 Qf9 Qi9 Qh8 Qd0 QNO.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem YiST {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:Y0v s hp tab size stride a ->YcTj owns tab stride a -> (forall b n,owns b n ->w2n b+n<=w2n hp) -> (forall cell,YcJ key size cell ->exists b n,owns b n/\YA b n cell) ->w2n key+size<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n tab ->Ylf size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Y0v t stop tab size stride new/\YcTj owns tab stride new.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay&Head&Empty)|(p&q&Ready&Range&Twice)].
- pose proof(YbWj s t tab(n2w 1)size stride(array_keys a) (array_nodes a) (array_order a) (n2w 0) (Yc9 a) (Word value)ret M T V Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G&Ready).
exists hp,a;split;[unfold Yn;rewrite G;exact H|].
split;[exact A|split;[lia|split;[|exact Sep]]].
refine(conj Min(conj Ak(conj An(conj Ao(conj End _))))).
right;exists(n2w 1),(n2w 2);split.
+apply YbcY;[unfold Yc9;lia|exact Ready].
+change(0<2<=2*array_half a/\2=2*1);lia.
- assert(L:YHX s hp tab size stride(Ywa owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
assert(Post:exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ YHX t stop tab size stride(Ywa owns tab stride)).
{ eapply Yble;[exact L| |exact H|exact A|exact High|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+intros ks ns os cap ns' os' Gap Nodes Order b len Hb.
destruct(Gap b len Hb)as(Header&_);pose proof(Bounds b len Hb)as Bound.
split;[exact Header|split;[left;exact Bound|split;left;lia]].
+intros ks ns os cap pos next Fresh Gap.
pose proof Fresh as(((_&_&_&_&Small&_) &_) &_).
apply Yblk;[unfold Ylf in Width;lia|exact Small|exact Fit| |].
*intros cell Kind;destruct(Query cell Kind)as(b&len&Hb& [_ Last]);specialize(Bounds b len Hb);lia.
*intros cell Kind;destruct(Query cell Kind)as(b&len&Hb&Own).
destruct(Gap b len Hb)as(A1&B&C&D);unfold Ybli.
pose proof(contained_outside _ _ _ _ _ Own A1);pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto.
}
destruct Post as(stop&P&Al&Span&R).
destruct(YcTk _ _ _ _ _ _ R)as(new&Contents&S).
exists stop,new;exact(conj P(conj Al(conj Span(conj Contents S)))).
Qed.
End QcUO.
Module QcUP.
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
Import Qcx Qau QbM QdZ Qar Qae Qad QU QQ QN QT QayL QcUO Qcv Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YiSU(hp:word 64)item next:=forall b len,w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->forall c k,YV next c k ->YU b len c k.
Lemma YiSV hp item:YiSU hp item item.
Proof. intros b len _ D;exact D. Qed.
Lemma YiSW(hp h:word 64)item next:w2n hp<=w2n h ->YiSU h item next ->YiSU hp item next.
Proof. intros G Step b len L;exact(Step b len ltac:(lia)). Qed.
  Theorem YiSX {F}(s t:state 64 F)hp ws item owns key value ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->YbY s hp ws item ->Yau owns item -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yca 32(YeLx ws owns)key ->Ya s(strlit "t")(Yq item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop arrays,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws(YdN item arrays) /\Yau owns(YdN item arrays) /\ YiSU hp item(YdN item arrays) /\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low Cache Away Bounds Query T K V Run.
destruct(YeLy s t hp ws item owns key value ret M H A Limit Low Cache Away Bounds Query T K V Run)as(stop&arrays&Ptr&Al&Span&Next&Clear&Keep).
exists stop,arrays;refine(conj Ptr(conj Al(conj Span(conj Next(conj Clear(conj _ Keep)))))).
destruct Cache as(_&_&Width&Older&Ready).
destruct Query as(Fit&Cover).
set(regions:=YeLx ws owns).
assert(Header:YV item(Yq item)88)by(left;auto).
pose proof(proj2(Ydn s hp item _ _ Ready Header))as Room.
assert(Apart:Yau regions item).
{ intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Ydn s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
intros b n Before Gap.
set(X:=fun(c:word 64)k=>regions c k \/ (c=b/\k=n)).
assert(Sep:Yau X item).
{ intros c k d j[R|(-> & ->)];[exact(Apart c k d j R)|exact(Gap d j)]. }
destruct Ready as(Base&Key&Wide&Contents).
destruct(YiST s t hp(Yq item)(Yav item)(table_stride item)(table_lanes item) (table_arrays_at item)X key value ret Contents(proj1(YfH X item)Sep)ltac:(intros c k[R|(-> & ->)];[exact(proj2(proj2(RegionBounds c k R)))|exact Before])ltac:(intros a W;rewrite Width in W;destruct(Cover a W)as(c&k&R&Cell);exists c,k;exact(conj(or_introl R)Cell))ltac:(now rewrite Width)H A Limit Base Key eq_refl M T K V Run)as(top&other&_&_&_&New&S).
assert(R:YaC t top(YdN item other))by exact(conj Base(conj Key(conj Wide New))).
destruct Next as(_&_&_&_&Actual).
pose proof(Ya8 t stop top(YdN item arrays)(YdN item other) (YaQ _ _ _ Actual)(YaQ _ _ _ R)eq_refl)as E.
rewrite E;intros c k;exact(proj2(YfH X(YdN item other))S b n c k(or_intror(conj eq_refl eq_refl))).
Qed.
End QcUP.
Module QcUQ.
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
Import QaD Qp6 QT QU QiQ FirstDirectRows QQ QdZ QIS QbFE QJ Qaj Qanb QN Qau SiteTracker Qae Qa7 Qas QayH QayL Qad Qcx.
Import QbTX QcUP.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition YiSY {F}(t:state 64 F)(hp ws:word 64)item:=exists stop next,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws next/\YiSU hp item next.
Lemma YiSZ {F}(x y:state 64 F)hp ws item:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YiSY x hp ws item ->YiSY y hp ws item.
Proof.
intros E D B(stop&it&P&S&C&Step).
pose proof(f_equal snd E)as Gg;cbn in Gg.
exists stop,it;split;[unfold Yn in*;rewrite Gg;exact P|].
exact(conj S(conj(cache_transfer x y stop ws it E D B C)Step)).
Qed.
Theorem YiSa {F}(e t:state 64 F)root hp fp sp ws item owns v:mapped e ->Ya e(strlit "root")root ->YbY e hp ws item ->YaH e hp fp sp ->YbA hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yca 32(YeLx ws owns)root ->evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->YiSY t hp ws item.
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
assert(Base:YiSY e hp ws item).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|apply YiSV]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Ygj(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1&_&Bu1&_).
subst t u;apply(YiSZ e);[unfold Yx in*;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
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
destruct(YiSX e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)as(stop3&arrays&P3' &Al3&Span3&CacheZ&_&Step&_).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Ygj(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YI _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1&_&Br1&_).
subst t u last u3.
apply(YiSZ z3);[unfold Yx in*;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(YdN item arrays);split;[exact P3'|split;[lia|exact(conj CacheZ(YiSW hp stop item _(proj1 Span)Step))]].
Qed.
End QcUQ.
Module QcUR.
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
Import QbNA QbTZ QbTd QbTI QbTY QP7 Qaw QaF Qah Qai Qcj Q6B Qb0 Qab Qanb QY QG QayN QbM Qan Qcm QQ Qac QbTW QaX2 QJ QN Qau Qar6 QbID Qae Qas Qcx QbTX Qct QdZ QayL Qar QcKg QcUQ QcUP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiSb {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item v:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Yb5 s Yc2 Yc1 YG ->Y54 s ws lo hi ->w2n YG<=w2n ws ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->w2n ws<=w2n hp ->88<=w2n empty ->w2n empty+32<=w2n ws ->reached YyL s YwA e ->Y7 e ->(exists h,Yn e h/\w2n hp<=w2n h/\YbY e h ws item) ->evaluate(YwA,e)=(Some(panSem.Return v),t) ->YiSY t hp ws item.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into(h&f&p&Ar&Ord) (h' &P&Span&C)Run.
unfold Yn in P;rewrite(proj1 Ar)in P;injection P as<-.
pose proof(YgFv s hp ws nib lo hi M(proj1 A) (proj1(proj2 O))Layout Forest Floor Nib Room)as Leaf.
destruct(YgG0 s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)Default Hash Leaf Lo Hi EL EH Into)as(root&R&L&U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
set(X:=fun(b:word 64)len=>b=n2w 88/\len=w2n ws+40-88).
pose proof C as(_&_&_&Before&Ready).
assert(Apart:Yau X item).
{ intros b len c k(-> & ->)Sg;left;pose proof(proj1(Ydn e h item c k Ready Sg)).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len(-> & ->).
pose proof(proj2(Ydn e h item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Query:Yca 32(YeLx ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j&J& ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;split;reflexivity|].
unfold YA;rewrite(Yov root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
destruct(YiSa e t root h f p ws item X v(path_mapped _ _ _ _ M Into)R C Ar Ord(proj1(proj2 Ord))Low Apart Valid Query Run)as(top&next&Ptr&Grow&Cache&Step).
exists top,next;split;[exact Ptr|split;[lia|exact(conj Cache(YiSW hp h item next Span Step))]].
Qed.
Theorem YiSc input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys YyL s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbA hp fp sp ->Yb5 s Yc2 Yc1 YG ->Y54 s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->evaluate(YyL,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\YiSU hp item next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgEU s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(Yhy8 input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yxv s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgG2 _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yl t)h);rewrite Done;exact Hz|exact(conj(Yxv z t h ws item Done Cz)(YiSV hp item))].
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
destruct(YiSb s e y hp fp sp lo hi ws nib empty code_hash item out Ms A O Layout Forest(proj1 Work)Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(Yxv z e h ws item Entry Cz))))Call)as(top&next&Hy&Grow&Cy&Away).
assert(Hu:Yn u top)by(change(Yn(Yl u)top);rewrite Next;exact Hy).
destruct(Yi1g input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(Yxv y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgG2 _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yl t)fin);rewrite Exit;exact Hf|exact(conj(Yxv last t fin ws next Exit Cf)Away)].
Qed.
Theorem YiSd input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->Yn s hp ->YbY s hp ws item ->YgGA s ws ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\YiSU hp item next.
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaH in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(Y9D input ctxt s0 k sys Ycs s D Sys At)as Eq.
destruct(Ydqd _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YyL,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycs s YyL e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgG2 _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y54 e ws lo hi).
{ apply(Ycnl s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(YiSc input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(Yxv s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yl t)top);rewrite Frame;exact Ptr|split;[exact(Yxv z t top ws next Frame Ready)|exact Away]].
Qed.
End QcUR.
Module QcUS.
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
Import QZQ QcC Qhb Qfk QYy QbTd QaF Qey Qa9 Qai Q6B QJ Qb0 QeG QcKh Qo5 QN Qar Qau QG Qae QcUR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiSe input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in let tables:=(old++fresh)++warm in let X:=Yi1j bs tx msg kb tables in reached QG.entry_call start Yz sys ->reached Yz sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n ws<=w2n msg ->Yal bs tx ->Yaz s ws item ->YfYS ws item bs -> (forall b len,Yop ws item b len ->YU b len kb 32) ->YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (forall r,List.In r tables ->Yau(Yop ws item)r) ->YgGA s ws ->Yt4 bs tx msg item ->w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ych s ws bs ->exists next,Yo1 t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg next/\YoX hp item next.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place.
destruct(Yi1k input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_&next&Gap&Keep&Cache).
exists next;split;[exact(conj(Keep Place)Cache)|split;[exact Gap|]].
destruct Live as(h&H&_&_&Min&Ready).
pose proof(proj1 Lay)as Ptr;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(YiSd input ctxt s0 fuel sys s t lower hp ws item ret D Sys At U P Work Ptr Ready Reader Run Time)as(top&other&Pt&New&Apart).
pose proof Cache as((hp' &Ptr' &Al&Max&_) &_).
unfold Yn in Pt,Ptr';rewrite Pt in Ptr';injection Ptr' as<-.
assert(Curr:Yaz t ws other)by(exists top;exact(conj Pt(conj Al(conj Max(conj Min New))))).
destruct(live_cache_unique t ws next ws other(proj1 Cache)Curr)as(_& ->).
intros b len _ _ Bound;exact(Apart b len Bound).
Qed.
End QcUS.
Module QcUT.
Import QcTb Qda Qaa QZ.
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
Import QblB QbSv QYy Qb9g Qb9S QbTd Qci Qag QP7 Qaw Qb9H Qan Qvk QaF Qah QaE QgF Qm4 QQ Qa9 Qac Qai Q6B Qaq QJ Qb0 QcKm QeG QcUS Qo5 QcKg Qcr QY Qbi QN Qar Qau QG Qae Qb3 Qey.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YiSf input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first ret prior kbuf address lo inner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n ws<=w2n bs ->Yal bs tx ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yt4 bs tx msg item ->YgGA s ws ->YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner -> (forall c k,YV item c k ->YU log YP c k) -> (forall r,List.In r inner ->Yau(YV item)r) ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Qda.account_snapshot s t bs tx/\Ycc s t bs tx msg fence first/\YbK t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner) /\ exists next,Yo1 t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg next/\forall hp,Yn s hp ->YoX hp item next.
Proof.
intros D start Sys At U P Work WS Order K88 KB Before After(Place&Live&Key&Kb&hp&old&fresh&warm&Lay&Sep)Loc Reader Rows Journal ClearInner Run Time.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_).
split.
2:{ destruct(YiSe input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret D Sys At U P Work ltac:(lia)Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place)as(next&Post&Gaps&Step).
exists next;split;[exact Post|split;[exact Gaps|]].
intros h0 P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;exact Step. }
destruct Live as(h&Ptr&_&_&Min&WC).
set(tables:=inner++(old++fresh)++warm)in*.
set(X:=Yi23 bs tx msg log tables)in*.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(Y9D input ctxt s0 fuel sys Ycs s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YP)with 16777216;change(YP)with 16777216 in After;lia. }
pose proof(Yf26 s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcF s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
assert(Clear:Yau X item).
{ intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Part)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YU;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- unfold tables in I;apply in_app_or in I as[I|I].
+destruct(ClearInner r I c k b len Seg Part);[right|left];assumption.
+destruct(Sep r I c k b len(or_intror Seg)Part);[right|left];assumption.
- exact(Journal c k Seg). }
destruct(Yi1i input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)as(stop&next&Top&Ready&Away&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:YgD s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(Ycs,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yn in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf31 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9g.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Ycs,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(YhV Ycs s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yn in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold Yf31;cbn[List.In];tauto. }
assert(Cells:forall a,YgCe bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YA b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YA in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[[C|[C|[C|(r&b&len&I&Sg&C)]]]|C].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+apply(Frame log YP a);[right;auto|exact C].
}
assert(KeepLayout:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Cells;left.
destruct A as[Part|[Part|[Part|(r&b&len&I&Sg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
{ pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&_).
refine(YiQm s t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply KeepLayout;left.
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Group row(in_or_app _ _ _(or_intror InGroup))))|].
intros b len a Part Cell;apply KeepLayout;right;right;right;exists row,b,len;auto. }
split;[exact(Y1t s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte KeepLayout)|].
exact(Ygsk s t stop bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp old fresh warm inner Rows Lay After Dom Byte Counters Bs Ts Cells Top Al Span).
Qed.
End QcUT.
Module QcUU.
Import QcTi Qda QgS.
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
Import QFe Qjn Qhb Qyx QbTF QYy QbhK QbhQ QbhL QFt QbFO QbO6 QT QU Qvk QaF Qah QaE QQ Qa9 Qac Qai Q6B Qaf QJ QaW Qb0 Qab QeG QcKd QcKe QcUT Qo5 Qcr QaL QN Qar Qau QG Qae Qb3 QjQ QaC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiSg body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(body=Yh guestFn_get_storage_original \/body=YCw) ->reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbQ c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych c ws bs ->Yt4 bs tx msg item ->Yal bs tx ->Yg6 c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+32<=w2n bs ->YbK c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner -> (forall u len,YV item u len ->YU log YP u len) -> (forall r,List.In r inner ->Yau(YV item)r) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Qda.account_snapshot c t bs tx/\ Ycc c t bs tx msg fence first/\ YbK t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner/\ exists next,Yo1 t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg next/\forall hp,Yn c hp ->YoX hp item next.
Proof.
intros D start Choice Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,reached Yz sys(Yh guestFn_record_pre_state_read)en/\Yl en=Yl c/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yl before=Yl fin/\Ya before(strlit "addr")addr/\ reached Yz sys Ycs before/\evaluate(Ycs,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(Y1O _ sys c t addr v At(YJ _ _(proj1 Ms)_ _ At)Addr Run).
- exact(YfxV _ sys c t addr v At(YJ _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- split;[exact(Yd3 c c t bs tx E(Yji c bs tx))|].
split;[exact(Ya3 c t bs tx msg fence first E)|].
split;[exact(YcW c t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L E Rows)|].
exists item;split;[exact(Yp8 c t ws item kb bs pl rows n bo arr tx log builder msg fence first E(conj Placed Cache))|].
split;[exact Loc|intros hp H q len _ _ _ Clear;exact Clear].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(Yii c mark bs addr Entry Key)as Rk.
pose proof(Y4b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi1a c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaP _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi1c input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(RowsB:YbK before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner).
{
apply(YcW marked before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Next).
exact(proj2(Ygln mark marked bs pl rows n bo arr tx log builder msg fence first prior kbuf address low inner addr val Mm L Rk(YcW c mark bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Entry Rows)A Write)).
}
assert(Place:Ych before ws bs).
{
apply(Yhn c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yam mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0. }
pose proof(Yi1Z mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
}
destruct(YiSf input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first v prior kbuf address low inner D Sys Path U P Work WS Order K88 KB B L(conj Place Cb)Loc Ready RowsB Log Sep Read Time)as((AfterMark&Resume&Rt) &next&Pc&Gaps&Grow).
split.
{ pose proof Rows as(_& (_&_&_&_&_&RM0&_) &_).
refine(Yd3 c done_ t bs tx Exit _).
refine(Ycg c before done_ bs tx _ AfterMark).
refine(Yd3 c marked before bs tx Next _).
refine(Ycg c mark marked bs tx(Yd3 c c mark bs tx Entry(Yji c bs tx))_).
refine(YiR3 mark marked bs pl rows n bo arr tx log builder msg fence first addr val(Ycr c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry RM0)_ Mm A Write).
destruct Rk as(h0&row&Hp0&Slot0&R0&Size0& [(Hi&Fit0)|Resident]).
- left;left;split;[exists h0,row;auto|rewrite Size0 in Fit0;auto].
- right;exists h0,row;auto 6. }
split.
{ refine(Yfa c mark t bs tx msg fence first(Ya3 c mark bs tx msg fence first Entry)_).
refine(Yfa mark marked t bs tx msg fence first _(Yfa marked before t bs tx msg fence first(Ya3 marked before bs tx msg fence first Next) (Yfa before done_ t bs tx msg fence first Resume(Ya3 done_ t bs tx msg fence first Exit)))).
destruct(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_).
assert(Tables:Yam mark bs pl rows n bo arr tx log builder msg fence first)by(exists h0,o0,f0,w0;exact Lay0).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM mark bs tx msg fence first base X Tables RX)as Joined.
apply(YdZ marked bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(Yglm mark marked bs tx msg fence first addr val Ow Mm Rk A Write Joined ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))). }
split;[exact(YcW done_ t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Rt)|].
exists next;split;[exact(Yp8 done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H.
destruct(proj1 Cache)as(h0&Hp&_&Limit&_).
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Init:Yn mark hp)by(change(Yn(Yl mark)hp);rewrite Entry;exact H).
destruct(YhV(Yh guestFn_record_pre_state_read)mark marked(w2n hp)val(proj1 Mm)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Init(conj(N.le_refl _)Limit)))Write)as(top&Ptr&BoundTop).
assert(Top:Yn before top)by(change(Yn(Yl before)top);rewrite Next;exact Ptr).
intros u len Lo Sz Fit;exact(Grow top Top u len Lo Sz ltac:(lia)).
Qed.
End QcUU.
Module QcUV.
Import Qda.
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
Import Qjn Qhb QYy QbhK QFt QbFO Qr2 QU Qvk QaF Qah QaE QQ Qa9 Qac Qai QJ Qb0 QeG Qo5 QcUN QcUU QY QN Qar Qau SiteTracker QG Qay Qbx Qae.
Import Qb3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiSh input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let body:=YfU in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbQ c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych c ws bs ->Yt4 bs tx msg item ->Yal bs tx ->Yg6 c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YD bs)+64<=w2n log ->Ygg c tx ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->YbK c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner -> (forall u len,YV item u len ->YU log YP u len) -> (forall r,List.In r inner ->Yau(YV item)r) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Qda.account_snapshot c t bs tx/\ Ycc c t bs tx msg fence first/\ YbK t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner/\ exists next,Yo1 t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg next/\forall hp,Yn c hp ->YoX hp item next.
Proof.
intros D start body Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
assert(W88:88<=w2n ws)by(pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge;lia).
destruct(storage_read_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb prior kbuf address low inner K88 KB Gap L Rows W88 Placed Mc Addr Sk Order Links Cache Key Run)as(mid&last&Lex&End&Exit&Arg&Readable&Prefix&Place&R&FromKey&Early&Grow).
destruct(YiSg YCw input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner D(or_intror eq_refl)Sys(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Lex))U P Work WS B L Prefix Place Loc Order Readable Arg K88 ltac:(lia)R Log Sep End Cut)as(FromRead&Late&Last&post&Pc&Gaps&Step).
split;[exact(Yd3 c last t bs tx Exit(Ycg c mid last bs tx FromKey FromRead))|].
split;[exact(Yfa c mid t bs tx msg fence first Early(Yfa mid last t bs tx msg fence first Late(Ya3 last t bs tx msg fence first Exit)))|].
split;[exact(YcW last t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Last)|].
exists post;split;[exact(Yp8 last t ws post kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H b len Low Sz Bound;destruct(Grow hp H)as(top&Ptr&Le).
exact(Step top Ptr b len Low Sz ltac:(lia)).
Qed.
End QcUV.
Module QcUW.
Import QaT Qda.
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
Import panLang.
Import QLn QYy QbhK QbNl QbIV QbNx QFt Qih QZ QT QaF Qao QaE QaU QdL Qkt QdI QQ Qa9 Qai QJ Qb0 QeG QcUL QcUJ QcUV QY QN Qar Qau SiteTracker QG Qay Qbx.
Import QbZn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiSi input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->w2n ws<=w2n bs ->lower<=clock(snd(evaluate(Yz,sys))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word addr -> (forall u len,YV cache u len ->YU log YP u len) -> (forall r,List.In r items ->Yau(YV cache)r) ->let P:=fun x=>YiSN x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in let Post:=fun x=>YiSQ x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yt4 bs tx msg cache ->P h ->mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQJ h rec bs pl rows n bo arr tx log builder msg fence first ev ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->Post t/\Qda.account_snapshot h t bs tx.
Proof.
intros D start Sys At U Pair Work WS Cut Safe Ptr Cell Sep Inner P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Q Run Good.
refine(YiSR h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames _ Q Run Good).
intros x z site args body ls rt v Lex Here En Body _(Rows&Pl&Marks&Read&hp&H&Bound).
pose proof(proj2(Yfw4 h x(fun _=>True)site args(proj1 M)Logic.I ltac:(unfold YlG;intros;exact Logic.I)Lex Here))as ->.
pose proof(proj1 Links)as(top&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n top<=scratchStart)in Lim;lia).
pose proof(YgT0 h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(YfwR x addr args body ls rt(Yda _ _ _ _(proj1 M)Lex)Target Here En)as(-> &Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here En)as Hit.
destruct(Yp8 x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place&Prefix).
destruct(YiSh input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first kb addr ws cache v prior kbuf address lo items D Sys(reached_trans _ _ _ _ _ _ At Hit)U Pair Work WS Before After Prefix Place Loc Order(Yii x c bs addr eq_refl Read)Arg Lo Hi Buffer(proj2(YgP x c tx msg eq_refl)Marks) (All _ _(Yaa _ _ _ _ Lex)) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)Sep Inner Body Cut)as(Snap&_&Rz&next&Pc&Gaps&Step).
split;[|exact(Ycg x c z bs tx(Yd3 x x c bs tx eq_refl(Yji x bs tx))Snap)].
split;[exact Rz|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros p len Min Size End;exact(Step hp H p len Min Size ltac:(lia)).
Qed.
End QcUW.
Module QcUX.
Import QaT Qda.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QLn QYy QbhK QdU QFt Qr2 QZ QT Qag Qja Qsd QcJr QZy Qfb Qd5 Qvk QaF Qao QbI Qah Qa8 QyX QyM QaE Qkt Qtp QcJe QdI QQ Qac Qai Qdh QJ Qb0 Qab Qaj QeG QcUL QcUM QcUW QcL3 QTX Qo5 QY QN Qar Qau QG Qay Qbx Qae Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Example load_keeps_bs:keeps_key(strlit "bs")Ydu Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiSj input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b ws cache kb prior kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Ykj s bs pl rows n bo arr tx log builder msg fence first ->Yaw s ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->Ya5 start ws ->w2n ws<=w2n bs ->w2n kb+128<=w2n ws ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yo1 s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->Yt4 bs tx msg cache -> (forall u len,YV cache u len ->YU log YP u len) -> (forall r,List.In r items ->Yau(YV cache)r) ->Qda.account_snapshot s t bs tx/\YbK t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\ exists next,Yo1 t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ Yt4 bs tx msg next/\forall base,Yn s base ->YoX base cache next.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner Links Target Kb Work WS Floor Before Buffer After Pl Rows Loc Sep Inner.
destruct(Yi2Y input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head&_).
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb0&Lo&Al&B&Key&Space).
unfold QZy.Yeo in Key;rewrite Kb in Key;injection Key as<-.
rename Kb into Key.
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yhyg input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(Yhyf input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u R.
destruct(YkZ input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(Yvx s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
assert(Re:Ygg s tx)by(split;apply Marks;cbn;tauto).
assert(Result:YiSQ t bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp/\Qda.account_snapshot s t bs tx).
2:{ destruct Result as((R&next&Pc&Gaps&Step) &Snap).
split;[exact Snap|].
split;[exact R|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros base H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;exact Step. }
refine(YiSS s t ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp Fetch Ms Fr Gap(YcS s ev rec St)Before After(proj2 Pl)_ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(YnF s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YhE s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
split.
- refine(YiSi input ctxt s0 k lower s g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r ws cache prior kbuf address lo items addr hp cm D Site Hit U P Work WS _ Safe _ _ Sep Inner ltac:(lia)ltac:(lia)Before Buffer After Loc _ Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg Q Act Flow).
+rewrite Run;exact Time.
+change(Yj(Yl g)ev 112=Word cm);rewrite E;exact Ptr.
+change(Yj(Yl g)cm 32=Word addr);rewrite E;exact Cell.
+refine(conj(YcW s g bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E Rows) (conj(Yp8 s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl) (conj(proj2(YgP s g tx msg E)Re)(conj(Yii s g bs addr E Read)_)))).
exists hp;split;[change(Yn(Yl g)hp);now rewrite E|lia].
- refine(proj1(proj1(proj1(proj1(Yhxx(fun _=>True)g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg(fun _ _ _ _=>Logic.I)_(fun _ _ _ _ _ _=>Logic.I)Logic.I Q Act Flow))))).
intros site f args Stack Here x body ls rt o z At(Bank&_)En Body Good.
exact(conj(YXn _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Bank En Body Good)Logic.I).
Qed.
End QcUX.
Module QcUY.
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
Import extra.
Import Qhr Qlt QdU Qat Qja Qd5 Qan QaF QbR QaG QbI Qah QaE QQ QbF Qai QJ Qab QeG QcUF QjP QcUX Qk0 Qgz Qjp Qj1 QvL QeK QaQ QN QG Qcu Qnn QlL QJx Qb3 QcTR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiSk input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->YZ x bs tx msg fence first owns ->YaI x ev rec tail ->You bs tx msg fence first x ->Ypo head bs msg x ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ys2 x msg ->YsS x bs tx msg fence first ->Yaw s ->lower<=clock t ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Yfk s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK t p b len ->YcK s p b len) ->YfX bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yqr s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e&rr&aa&ak&_&_&_&L)Buf Journal Stack(regions&Owned&All)Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Order&ws&item&WS&Work&Floor&_&Place&Cache&_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YwU input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head x bs tx msg fence first ev owns Query Rt(YuU head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfD bs tx msg fence first x s ev Eq Target)as T.
refine(YiSJ s t bs pl rows n bo arr tx log buf msg fence first _ ws item kb Old _ After(conj Place Cache)Reserved0 _ Back _).
- change(2701132496<=w2n bs)in Sponge;lia.
- exists regions;split;[exact(Ya3 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcK(Yl s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros address lo items Prev Loc Sep Inner.
exact(proj2(YiSj input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak ws item kb first(n2w 0)address lo items D Site Fetch Run X Fr Gap(proj2 L)U P Time Buf(proj1 Old)Links T Key Work WS Floor Before GapKey After(conj Place Cache)Prev Loc Sep Inner)).
Qed.
End QcUY.
Module QcUZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QhU QcC QbSt QbSu Qag Qd5 Qcq QaF QbB6 QbI QQ QbF Qbd Qac QJ Qab QN Qar QG Qae Qas.
Import Qyx Qhb QJN QeG Qgz Qjn Qnn.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import ListNotations.
Theorem YiSl {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first ws item kb:mapped start ->reached QG.entry_call start Yz s ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->Y7 s ->Yem s ->Ykp s bs tx msg fence first ev ->Y1P msg s((ev,rec)::tail) ->w2n ws+40<=w2n bs ->Yt4 bs tx msg item ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych s ws bs ->evaluate(Yz,s)=(None,t) ->Ych t ws bs/\Yaz t ws item.
Proof.
intros M Site Range Fetch N X Buf Arena Ready Res Clear Room Loc Cache Place Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E&_) &_) & (Act&_) &_&L88).
destruct(Yvr s ev Buf Arena(Ready ev E))as(H32&H64&Gas&Align&_).
pose proof Cache as(Live&_&_&hp&old&fresh&warm&Layout&_).
assert(Storage:YHa s ev l hp(fun a=>w2n a+8<=w2n bs \/exists base len,Yop ws item base len/\YA base len a)).
{ destruct(YgCa s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act L88 Res Layout)as(data&count&cap&H&Hi&Vec&Pos&Fit&Low&Top&Gap&_).
pose proof Layout as(_&_&_&F1&F2&F3&F4&F5&_).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
assert(Below:forall base len,Yop ws item base len ->w2n base+len<=w2n hp).
{ pose proof Live as(h&Hh&_&_&Ws&C).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
intros b k I;exact(proj2(proj2(YlB s hp ws item Ws C b k I))). }
intros a A.
assert(FitA:w2n a+8<=w2n hp).
{ destruct A as[| (b&k&I&W)];[lia|specialize(Below b k I);unfold YA in W;lia]. }
split;[exact FitA|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&_).
destruct A as[|(b&k&I&W)];[lia|].
unfold YA in W;destruct I as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b k Seg)))as[High|End];[|lia].
assert(Alloc:YcK s ev data(8*cap)).
{ right;exists l,cap;exact(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Clear ws item Live ev rec(or_introl eq_refl)data(8*cap)Alloc b k Seg High).
unfold YU in Clear;lia. }
destruct(Y7R start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as(_&Bs&Ts&Keep&_&stop&Ptr&Al&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
split.
- refine(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros x _ Bound;apply Keep;now left.
- destruct Live as(h&H&_&_&Low&C).
pose proof(proj1 Layout)as H0;unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(YiR s t hp stop ws item C(proj1 Bounds)_ D B _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
+intros base len a R W;apply Keep;right;exists base,len;auto.
Qed.
End QcUZ.
Module QcUa.
Import Qov.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy QbSt Qrp QbdO Qb3 QJN QZ Qgi Qd5 Qcq QaF QbR QbI QQ QbF Qac Qh3 QJ Qab Qaj QcKa Q6n QlL QeK QlS QN QG Qae Qas.
Import Qfk Qat Qja QaE QeG Qgz QcTQ QwJ QcUZ QcRv QbSv Qb4n QnS QaI Qar Qlt QbSs.
Import extra.
Import ListNotations.
Import QcM Qgw QcTR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiSm input ctxt s0 k(en u:S)root stack ev rec tail l op bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yar=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->YaI en ev rec tail ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yad en ev ->Y7 en ->Yem en ->Ykp en bs tx msg fence first ev ->YuH en ->w2n log+YP<=w2n tx ->evaluate(Yz,en)=(None,u) ->Yd9 en u ev rec ->Yfk en u bs tx msg fence first ->YfX bs pl rows n bo arr tx log buf msg fence first en((ev,rec)::tail) ->YfX bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yqr en u.
Proof.
intros D start M Site Range Fetch N X Chain C Buf Arena Ready Res Order After Call Obs Move Old.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(Yim input ctxt s0 k en D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(YkC input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&item&W&_&_&Loc&Place&Cache&Sep).
pose proof Cache as(Live&_&_&hp&old&fresh&warm&Lay&_).
pose proof Lay as(Ptr&_&Hi&_).
destruct(Yi1E en ev rec tail l Order Chain X)as(Tail&Big).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_&Pen&_&L).
destruct(Yvr en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
assert(Origin:Ygb7 en u ev rec tail l hp).
{ refine(Ygb9 start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _ M Site Range Fetch Men N X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yn x hp)by(change(Yn(Yl x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yj x ev 88=panSem.Word l)by(change(Yj(Yl x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YVp x ev tail)by(change(YVp(Yl x)ev tail);rewrite Eq;exact Tail).
exact(YgCd x ev rec tail l bs tx msg fence first hp more Px Lx(Ys3 en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
assert(Room:w2n ws+40<=w2n bs).
{ specialize(Sep ws 40(or_introl(conj eq_refl eq_refl)));unfold YU in Sep;lia. }
destruct(YiSl start en u root stack ev rec tail l op bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb M Site Range Fetch N X Buf Arena Ready Res(proj1(proj2(proj2 Old))C)Room Loc Cache Place Call)as(Pl&Li).
split.
2:{ refine(YiPz en u ws item item Live Li _).
intros base T b len _ _ _ Clear;exact Clear. }
refine(proj1(YiPw en u bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _)).
- intros w q Curr _ _.
destruct(live_cache_unique en ws item w q Live Curr)as(-> & ->).
exact(conj Li Pl).
- intros address lo items Rows Clear.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
pose proof(YgCf en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm items(proj1 Pen)L Res Lay After Ext(Clear C ev rec(or_introl eq_refl)))as Storage.
pose proof(YTN en u _ Men Fetch(YgCP op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YgCg en u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm items Rows Lay After Dom Byte J _).
exact(Y7R start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
- intros _ p r I b len Item.
pose proof Origin as(St&_&stop&Top&_).
pose proof(YiLC en u ev rec tail l hp stop root stack _ Chain N X Obs Top Origin Big(YiMp en ev rec tail Chain))as More.
destruct(More ev rec tail(YiMq en u ev rec tail root stack Chain N(proj1(proj1 St))Obs)p r I b len Item)as[Prev|(Fresh&_)].
+left;exact(conj C Prev).
+right;intros base A;unfold Yn in A,Ptr;rewrite Ptr in A;injection A as<-;exact Fresh.
Qed.
Theorem YiSn input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)YnS ->eval a Yar=Some(ValWord(w2w op)) ->Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->YbX start x ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->Y7 x ->Yem a ->w2n log+YP<=w2n tx ->evaluate(Yz,a)=(None,u) ->Yfk a u bs tx msg fence first ->Yip bs pl rows n bo arr tx log buf msg fence first y/\Yqr x y.
Proof.
intros D start M Site Hit Fetch Begin End Time(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_) (Full&Floor&Own&Order&Store)Arena Ready After Call Move.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
pose proof(Ygw x a root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:YaI a ev rec tail).
{ destruct Chain as(E1&R1&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(YhJ x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Yho start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya3 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(YeP(Yl x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Begin;exact Buf).
assert(Aa:Y7 a)by(change(Y7(Yl a));rewrite Begin;exact Arena).
pose proof(YEW x a Begin Order)as Oa.
destruct(Yi1E a ev rec tail l Oa C Xa)as(Tail&Big).
destruct(YiLE start a u root stack ev rec tail l(w2n op)bs tx msg fence first M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xa C R Ba Aa Ready(Ys3 x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))Tail Big(Yzm x a msg Begin Floor)(YBY x a bs tx msg fence first Begin Own)Oa Call)as(Xu&Obs&NewFloor&NewOwner&Ou).
enough(Post:YfX bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yqr a u).
{ exact(conj(YiMs start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Begin End Time Nest Spill Launch Xu Obs(proj1 Post))(YiQ0 x a u y Begin End(proj2 Post))). }
exact(YiSm input ctxt s0 k a u root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log buf msg fence first D M Site Range Fetch Nest Xa C R Ba Aa Ready(Ys3 x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))Oa After Call Obs Move(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))).
Qed.
End QcUa.
Module QcUb.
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
Import QjC Qbw QaD Qjn Q1w QbVt Qhb QGC QdU QbcQ QFt QT QU QbjM Qaw Qan Qvk QaF Qah QaE Qgy QQ QbO Qdc Qac Qai QbB QJ Qb0 Qab QcU6 Qfn QhD QnN QY QN Qte QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yri YgK panLang.Skip).
Local Lemma YiSo input ctxt s0 k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in mapped start ->reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Map Root U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E;exact(YcW a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yl en=Yl s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(YoG s en tx 8 20 key E Phase)as Tx.
pose proof(YoG s en bs 72 20 key E Block)as Bs.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(YgYN input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)GE). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YwG in Visit,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd8 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Yj6 _ _ _ _ End))).
destruct(Yq3 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YgK b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yri YgK panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_& (_&_&_&_&_& (hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygpd start b u hp Map(Yab _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
exact(Yxr b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc(fun k I=>YgYk b u(path_mapped _ _ _ _ Map Site)Empty k ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
Theorem YiSp input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya5 start ws ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->forall key,Ycv bs tx msg fence first s key ->Ya s(strlit "addr")key ->let R:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in R s ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych s ws bs ->R t/\Ych t ws bs/\YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge Before After Ix key Key Addr R Rows Prefix Placed.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(YiS5 input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P Run Time Work Sponge key)as Cache.
destruct(Yw7 bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident].
- assert(Mode:Yec s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(YpH s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
pose proof(Ygl s bs tx key(proj2(proj2 Ix))Mode)as Pair.
split;[|exact(Cache(or_introl Pair)Addr Prefix Placed)].
exact(YgJf input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D Root U P Run Time Sponge Before After key(proj1 Pair)(proj2 Pair)Addr Rows).
- split;[|exact(Cache(or_intror Resident)Addr Prefix Placed)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
exact(YiSo input ctxt initial k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items key ret D M Root U P Rows Before After Sponge(proj1 Resident)(proj2 Resident)Addr Run Time).
Qed.
End QcUb.
Module QcUc.
Import Qcp QS4 QcU5 QOR Qda QaC.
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
Import QFe QZY Qjn Qhb Qyx QdU QbNG Q6E QbVq QFt QT QFk Qfb QbZ Qwf Qan Qvk QaF Qao QSf QFv Qah QaE Qgy QaU Qtj QQ QbO Qbd Qac QyU QT5 Q0p Qai QJ Qb0 Qab Qaj QcUb QY QN QkG Q15 QG QKH Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiSq input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->let R:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let C:=fun x=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in R a ->Ych a ws bs ->C a ->(R u/\Ych u ws bs/\C u) /\ Qda.account_snapshot a u bs tx.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcS a ev rec St)as Floor.
set(Inv:=fun x=>R x/\Ych x ws bs/\C x/\YaB x ev rec/\Qda.account_snapshot a x bs tx).
assert(Same:forall x y,Yl y=Yl x ->Inv x ->Inv y).
{ intros x y F(Ry&Place&Cc&Stack&Snap).
split;[exact(YcW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Ry)|].
split;[exact(YoJ x y ws bs F Place)|].
split;[exact(YcT x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[|exact(Yd3 a x y bs tx F Snap)].
exact(Yey x y ev rec(f_equal(@Yx _)F)Stack). }
assert(BodyStep:forall h t r,reached Yz a(Yh guestFn_op_selfbalance)h ->Yl h=Yl a ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->Inv t).
2:{ assert(Return:R u/\dispatch_snapshot a bs pl rows n bo arr tx log builder msg fence first u/\ Ya6 u ev rec).
{ refine(Yfuv _(YiRz a bs pl rows n bo arr tx log builder msg fence first)Yz a a u ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Before After _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(H&_&_&X&Snap).
pose proof H as(_& (_&_&_&_&_&RM&_) &_).
exact(conj H(conj(conj RM Snap)(proj1 X))). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YgJZ Yz a a u 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl) (reached_root _ _)Fetch M Fr Floor Gap _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(_&L&H&X&_);exact(conj(proj1 X)(conj L H)). }
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Same a h E(conj Rows(conj Placed(conj Cache(conj St(Yji a bs tx))))))as I.
destruct(YfD bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygl5 Yz a h t ev cm target r Inv At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj2(proj2(proj2 Q))))))Same _ _ I Body Good).
- intros stmt x y o fuel Check Mx(Ry&Place&Cc&Stack&Snap)Call Flow.
pose proof(proj1 Stack)as Sx.
split;[exact(Yfe0 stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr Sx Call Flow Before After Ry)|].
split.
{ apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Place).
destruct(Yt1 stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_&_&Keep).
pose proof Cc as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia. }
split;[exact(Yfur ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr Sx Call Flow Cc)|].
split.
2:{ destruct(Yt1 stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_&_&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(Ycg a x y bs tx Snap(Y3u x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _)).
intros addr _ End _ _;exact(Keep addr End). }
exact(Y09 stmt x y ev rec fuel o Check Mx Fr Sx(proj1(proj2 Stack))(proj2(proj2 Stack))Call Flow).
- intros en z v Site(mid&Fee&Eq)Arg(Ry&Place&Cc&Q&Snap)Get.
pose proof(YiAe h mid en ev Mh(proj1(proj1(proj1(proj2(proj2(proj2 I))))))Fr Fee Eq)as Outer.
pose proof(Y5N a h en ev(YPv a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1 Q))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFy ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCY h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Yw7 bs tx msg fence first en target(Ymg bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YHl true en tx target).
{ destruct Query as[[L|H]|[resident _]].
- left;right;exact(Yi3Y en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact resident. }
destruct(Yfo en ev rec Q)as(sp&Sp&Bound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YJZ input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YtR en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMm en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKD en z ev rec Fr Gap Gk High Q)as Stack.
destruct(YiSp input ctxt s0 k a en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items D Root Site U P Get ltac:(lia)Work Sponge Before After(proj2 EnIx)target(Ymg bs tx msg fence first h en target Pass Key)Arg Ry Cc Place)as(New&Pl&Ca).
refine(conj New(conj Pl(conj Ca(conj Stack(Ycg a en z bs tx Snap _))))).
exact(YiR6 input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get ltac:(lia)Sponge(proj2 EnIx)target(Ymg bs tx msg fence first h en target Pass Key)Arg).
Qed.
Theorem YiSr input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->let R:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let C:=fun x=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in R a ->Ych a ws bs ->C a ->R u/\Ych u ws bs/\C u.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
exact(proj1(YiSq input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items D U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work Rows Placed Cache)).
Qed.
End QcUc.
Module QcUd.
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
Import extra.
Import Qlt QcC Qhb Qfk QdU Qat Qja Qd5 Qan Qvk QaF QbR QaE QbF Qai QJ Qab QeG QjP QTX QYA Qk0 QcUc Qgz Qjp Qj1 QeK QaL QaQ QN QG Qcu Qnn QcTR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiSs input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yl s=Yl x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->YZ x bs tx msg fence first owns ->YaI x ev rec tail ->You bs tx msg fence first x ->Ypo head bs msg x ->Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yaw s ->lower<=clock t ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Yfk s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YfX bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK t p b len ->YcK s p b len) ->YfX bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yqr s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets R Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yim input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as((_&Top) &ws&item&_&Work&_&_&Place&Cache&_).
pose proof(Yvx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first R Links ltac:(lia))as Ix.
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head x bs tx msg fence first ev owns Query Rt(YuU head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfD bs tx msg fence first x s ev Eq Target)as T.
assert(Step:forall address lo items,YbK s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->YbK t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items/\ Ych t ws bs/\Yaz t ws item).
{ intros address lo items Prev.
destruct(YiSr input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb first(n2w 0)address lo items D U P Site Fetch Run Time(proj1 X)Fr Gap Ix T Sponge Before After Work Prev Place Cache)as(Post&Pl&Live&_).
exact(conj Post(conj Pl Live)). }
refine(YiQ1 s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_&_&_&address&lo&prior&_&Hist&Fl&_).
destruct(Y9O s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items&Prev&_).
destruct(Step address lo items Prev)as(_&Pl&Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QcUd.
Module QcUe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import Qeb BBCopy Qlt QcM Qgi Qd5 QaF Qaa Qa5 Qao QfI QbR QbI Qbr QaR QbF Qwk QpS QJ Qab Qaj Qpg QlL Qgw Qgz QeK QN QG Qru.
Import extra.
Import ListNotations.
Import Qnn QbRv QZ QcTR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiSt(a out:S)ev rec:YH ev ->YcC a ev rec -> (forall x,Yep a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->forall b len,YcK out ev b len ->YcK a ev b len.
Proof.
intros(Pf&Roof&_)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yo;lia).
intros b len[Del|(l&cap&S0&D&Size&Rest)].
2:{ assert(Keep88:Yj out ev 88=Yj a ev 88).
{ apply K;[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]. }
rewrite Keep88,Slot in S0;injection S0 as<-.
assert(KeepV:forall i,List.In i[0;8;16] ->Yj out v i=Yj a v i).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;auto]|].
rewrite Off by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
rewrite KeepV in D by(cbn;tauto);rewrite KeepV in Size by(cbn;tauto).
right;exists v,cap;auto. }
left.
refine(YC2 a out ev tab b len Name _ _ Del).
- apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiSu(a u:S)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yd9 a u ev rec -> (forall x,Yep a ev x ->scratchStart<=w2n x ->memory u x=memory a x) ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK u p b len ->YcK a p b len.
Proof.
intros Nest Xa Obs Keep p r I b len Rs.
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
destruct I as[Pair|I].
- injection Pair as<- <-;exact(YiSt a u ev rec Fe(proj1(proj1(proj2 Xa)))Keep b len Rs).
- pose proof(proj1(proj2 Xa))as Ps.
destruct(Ymt _ _ _ _ _ Nest p r I)as(Above&Fr).
pose proof Ps as(_&Tl&_).
refine(Y3U a u ev p r _ Fr Above(Tl p r I)b len Rs).
intros addr HighAddr;apply Obs;split;[right;exact HighAddr|].
intro Ex;subst addr;rewrite Yo in HighAddr by(pose proof(w2n_lt r);lia);lia.
Qed.
  Theorem YiSv(start head x y a u:S)lower bs pl rows n bo arr tx log buf msg fence first Live Covered(op:word 8):YiLJ start head lower bs tx msg fence first Live Covered ->Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<=clock x ->Live x ->Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yfk a u bs tx msg fence first -> ((w2n op=60 \/List.In(w2n op)YnS) ->Yem a) ->Covered(w2n op) ->YbX start x ->YrW start bs pl rows n bo arr tx log buf msg fence first x -> (forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->YaI x ev rec tail ->xinv ev rec tail l a ->Yad a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YfX bs pl rows n bo arr tx log buf msg fence first a((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcK u p b len ->YcK a p b len) ->YfX bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yqr a u) ->Yip bs pl rows n bo arr tx log buf msg fence first y/\Yqr x y.
Proof.
intros Step Past On Time Lx Entry End Le Visit Fetch Call Low Move Copy Byte(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_) (Full&Old&Owned&Order&Store)Rule.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l&X) &_).
pose proof(Ygw x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(Yho start x bs tx msg fence first Full Old Owned))as Res.
destruct(Step x Past On Time Lx a u op Entry Visit Fetch Call Low Move Copy root stack ev rec tail l Nest Cx Res Xa Buf Byte)as(Xu&Obs&Keep).
enough(Post:YfX bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yqr a u).
{ exact(conj(YiMs start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End Le Nest Spill Launch Xu Obs(proj1 Post))(YiQ0 x a u y Entry End(proj2 Post))). }
refine(Rule root stack ev rec tail l Nest Cx Xa _ _ _(YiSu a u root stack ev rec tail l Nest Xa Obs Keep)).
- change(Yad(Yl a)ev);now rewrite Entry.
- exact(Yi3 x a bs tx msg fence first _(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 Res ev rec tail Cx)).
- exact(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)).
Qed.
End QcUe.
Module QcUf.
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
Import QdU Q6E QZ QFk QbZ Qwf QaF Qaa Qao QSf QFv Qah Qgy QfJ Qtj QQ QbO Qbd Qac QyU QT5 Q0p Qai QJ Qaj QcKS QY QN QkG Q15 QG QkI Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiSw input ctxt s0 k lower(a u:S)ev rec l bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->placeP a ev rec l ->placeP u ev rec l.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Pl.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(Yi0q a u ev rec l 71(or_introl eq_refl)Fetch M Fr Gap _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(placeP_data a h ev rec l(f_equal(@Yx _)E)Pl)as I.
destruct(YfD bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygl5 Yz a h t ev cm target r(fun x=>placeP x ev rec l)At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q))) (fun x y Eq=>placeP_data x y ev rec l(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx(X&Placement&Log)Step Flow.
exact(conj(Y09 stmt x y ev rec fuel o Check Mx Fr(proj1 X) (proj1(proj2 X)) (proj2(proj2 X))Step Flow) (Yf8a stmt x y ev rec l fuel o Check Mx Fr Gap X Placement Log Step Flow)).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAe h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y5N a h en ev(YPv a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YFy ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YCY h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Yw7 bs tx msg fence first en target(Ymg bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YHl true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3Y en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfo en ev rec(proj1 Q))as(sp&Sp&Bound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YJZ input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YtR en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMm en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKD en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
split;[exact Stack|].
assert(Same:forall i,i<=232 ->Yj z ev i=Yj en ev i).
{ intros i Small;unfold Yj;apply High.
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+intros base cap B0 C0;rewrite Same in B0,C0 by lia;exact(proj1(proj2 Q)base cap B0 C0).
+rewrite Same by lia;exact(proj2(proj2 Q)).
Qed.
End QcUf.
Module QcUg.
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
Import Qlt QbYc Qc81 QdU Qgi Qd5 QaF Qao QbI Qah Qgy QQ QbF Qbd Qwk Qac Qai QJ QcPT QcUf QeK QlS QN Qar Q15 QG Qad Qan QSI.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem YiSx input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first s ev ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfk s t bs tx msg fence first ->w2n YG<=w2n bs ->xinv ev rec tail l t/\Yd9 s t ev rec/\ (forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Fetch Run Time X Fr Gap Ix T Nest Buf C Move Sponge.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Hp&_&Lim&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YiSw input ctxt s0 k lower s t ev rec l bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Time St Fr Gap Ix T(conj St Place))as Post.
destruct(YiAf input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Time St Buf Fr Gap Ix T)as((_&Obs) &_).
assert(Keep:forall p,Yep s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YFq s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
exact(YiFX input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_introl Above)). }
assert(Heap:(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeP s p b len ->forall x,YA b len x ->memory t x=memory s x)).
{ intros p r I b len Item addr Cell.
destruct C as(owns&R&O).
destruct(O p r I b len Item)as(Own&Big).
pose proof R as(hp0&_&_&_&_&_&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len Own)as(_&_&Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YA in Cell;change(w2n Yy)with scratchStart in Cap;lia).
destruct(YWl s ev rec addr Fr Gap St LowWord)as(Clear&Hand&Live).
refine(YiFX input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_intror(or_intror(conj Sponge _)))).
exists owns,b,len;exact(conj R(conj Own(conj Big Cell))). }
pose proof(YhXW s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcUg.
Module QcUh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qdw Qa5 QbI QaI QbF QJ Qab Qpg QcS5 QlS QaL QN QcUg Qj1 Qk0 Qjp QjP QTX Qcu Qtj Qay QdU Qan QaQ Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiSy(start head:S)lower bs tx msg fence first Live(A B:N->Prop):YiLJ start head lower bs tx msg fence first Live A ->YiLJ start head lower bs tx msg fence first Live B ->YiLJ start head lower bs tx msg fence first Live(fun v=>A v \/B v).
Proof.
intros Left Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf[Hit|Hit].
- exact(Left x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
- exact(Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
Qed.
Lemma YiSz input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,Live x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log builder msg fence first/\Yaw x) ->YiLJ start head lower bs tx msg fence first(fun x=>Live x/\You bs tx msg fence first x/\Ypo head bs msg x) (fun v=>v=71).
Proof.
intros D start U P Bound(_&_&_&Limit&_)Sponge Query Tables x Prefix Enabled TimeX(LiveX&Keys&Targets)a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x LiveX)as(Rt&R&Links).
pose proof(Yvx x bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head x bs tx msg fence first ev owns Query Rt(YuU head bs msg x ev rec tail Targets Chain Missing)). }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(YiSx input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l D U P Site Fetch Run Time X Fr Gap(YfE x a _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (YfD bs tx msg fence first x a ev Eq Target)Nest _ _ Move Sponge).
- change(Yad(Yl a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(reservedRows&ResTables&All).
exists reservedRows;split;[exact(Ya3 x a bs tx msg fence first Eq reservedRows ResTables)|].
intros p r I b len Item;apply(All p r I b len).
change(YeP(Yl x)p b len);rewrite<-Eq;exact Item.
Qed.
End QcUh.
Module QcUi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qdw Qa5 QbI Qcs QaI QbF QJ QgS Qab Qpg QcS5 QlS QaL QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiT0 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbV bs tx log bo arr floor -> (forall x,reached driver head Yb7 x ->YbC x log) -> (forall x,Live x ->Yam x bs pl rows n bo arr tx log builder msg fence first) ->YiLJ start head lower bs tx msg fence first Live(fun v=>v=93).
Proof.
intros D start(Before&Bo&Arr&Tx&_)Journal Tables x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Journal x(Yck head x Prefix))as(J&Cap).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Gl:globals a=globals x)by exact(f_equal(@globals 64 _)Eq).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(YiLa input ctxt s0 k a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l D Site Fetch Run X Fr Gap(Ycr x a _ _ _ _ _ _ _ _ _ _ _ _ Eq(Tables x LiveX))Before ltac:(lia)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Nest _ _ Move).
- change(Yad(Yl a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya3 x a bs tx msg fence first Eq owns R)|].
intros p r I b len Item;apply(All p r I b len).
change(YeP(Yl x)p b len);rewrite<-Eq;exact Item.
Qed.
End QcUi.
Module QcUj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qdw Qan Qa5 QaI Qai QJ QcSB QiH QjP QcS0 QcKU QcUh QcUi Qpg QYA Qgw Qgz QcL1 Qjp Qj1 QaL QaQ QN QG Qay Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiT1(v:N):=(v=93 \/v=71) \/(YiLf v \/v=84).
Section Steady.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).
Definition YiT2 x:=Live x/\ YhO start head bs pl rows n bo arr tx log buf msg fence first Live x/\ Yip bs pl rows n bo arr tx log buf msg fence first x.
Definition YiT3 x:=YiT2 x/\You bs tx msg fence first x/\Ypo head bs msg x.
  Lemma YiT4 lower:Yi0v start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YiT3.
Proof.
intros x Past On Time((Lx& (_&_&_&J) &Store) &_)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Eq(Store ev rec tail Chain))as(Owner&Loc&High&Write).
destruct(YiMk a _ bs pl rows n bo arr tx log buf msg fence first 84 Owner Loc(fun r w i c p v h b n d=>High r w i c p v h b n(or_introl d)) (fun _=>R) (fun E=>False_rect _ ltac:(discriminate E)))as[(ws&item&W&B&P&_)|(Read&_)].
- exact(Yi2W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P(proj1(J Past Lx a Eq))R).
- exact(Read eq_refl).
Qed.
End Steady.
Theorem YiT5 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,reached driver head Yb7 x ->YbC x log) -> (forall x,Live x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->YiLJ start head lower bs tx msg fence first(YiT3 start head bs pl rows n bo arr tx log buf msg fence first Live)YiT1.
Proof.
intros D start U P Bound Geo Front Query Journal Tables.
set(Active:=YiT3 start head bs pl rows n bo arr tx log buf msg fence first Live).
set(builder:=BuilderKeyBuffer buf).
refine(YiSy start head lower bs tx msg fence first Active(fun v=>v=93 \/v=71) (fun v=>YiLf v \/v=84) (YiSy start head lower bs tx msg fence first Active(fun v=>v=93) (fun v=>v=71) (YiT0 input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor Active D Geo Journal(fun x H=>proj1(proj2(Tables x(proj1(proj1 H)))))) (YiSz input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns(YiT2 start head bs pl rows n bo arr tx log buf msg fence first Live)D U P Bound Geo Front Query(fun x H=>Tables x(proj1 H)))) (YiSy start head lower bs tx msg fence first Active YiLf(fun v=>v=84) (YiLg input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _) (YiLV input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _(YiT4 start head bs pl rows n bo arr tx log buf msg fence first Live lower)))).
- intros x Past On Time((Lx& (_&_&_&J) &_) &_)a Eq.
destruct(J Past Lx a Eq)as(_&Base&_&_&Act&Core&_).
exact(conj Base(conj Act Core)).
- intros x Past On Time((Lx& (_&_&_&J) &_) &_)a Eq.
destruct(J Past Lx a Eq)as(_&_&_&_&Act&_);exact Act.
Qed.
End QcUj.
Module QcUk.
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
Import QcC Qfk QPE QbVa Qat QaE QcTR QfL Qud Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiT6 {F}(s x y:state 64 F)ws item:Yaz x ws item ->Yaz y ws item ->Yqr s x ->Yqr s y.
Proof.
intros X Y Prior hp w old post H A B.
destruct(live_cache_unique y ws item w post Y B)as(-> & ->).
exact(Prior hp _ _ _ H A X).
Qed.
Lemma YiT7(s x y:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YlP x y ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yqr s x ->Yjh y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yqr s y.
Proof.
intros Before After Op Pre Prior.
split;[exact(YAh x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
destruct Pre as(_&item&address&inner& (Place&Prefix) &_).
pose proof Prefix as((hp&H&A&Cap&_) &_).
destruct Op as(G&D&Byte&K).
refine(YiT6 s x y ws item(proj1 Prefix)_ Prior).
refine(proj1(proj2(YgJB x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _))).
- unfold Yn;now rewrite G.
- intros;now rewrite G.
- intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
Qed.
End QcUk.
Module QcUl.
Import QcU5 QgS Qda Qy9.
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
Import QbNG QFt Qat QT QU QaF Qao QaE QaU QcK7 QQ Qbd QaA Qcp QJ Qab Qaj QfL QgM QN QJV Qap QcUk.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiT8(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first address lo:let builder:=BuilderKeyBuffer buf in let I:=fun x:state 64 HostMemory.HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\Qda.account_snapshot s x bs tx in eval s Yar=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r -> (forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->I y/\Ya6 y ev rec) ->evaluate(Yz,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Body Call.
set(en_d:=YaY s(n2w 85)).
pose proof(Yix Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yah r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yl z=Yl y/\I y/\Ya6 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG Yz s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(YAF Yz s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((prior& (rn&inner&Data) &Bound) &Snap) &Stack).
pose proof Data as(_&_&_&_&RM&_).
pose proof(Ycr y z _ _ _ _ _ _ _ _ _ _ _ _ SF RM)as Rz.
destruct(Yfuu bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After(dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first) (YiRz s bs pl rows n bo arr tx log builder msg fence first)s t _ ev rec Fetch M Fe Low Gap ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;split;[exact(YcW y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After SF(ex_intro _ prior(conj(ex_intro _ rn Data)Bound)))|];split;[exact(conj Rz(Yd3 s y z bs tx SF Snap))|exact(YiC y z ev rec(f_equal(@Yx _)SF)Stack)])Call)as((next& (count&RowsNext) &LowNext) & (_&Finish) &_).
split;[|exact Finish].
exists next;split;[exists count,inner;exact RowsNext|exact LowNext].
Qed.
End QcUl.
Module QcUm.
Import QPE Qbb.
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
Import QbhA QbNm Qyx QbhN QbUY QbUb QbUw QbUc QbNi QFh Qat QT Qcl Qao QaE QaU QAJ QQ Qa9 Qaq QJ QfL Qud QN SiteTracker Qay Qbx Qad.
Import QcTR QcUk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiT9(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r(J:state 64 HostMemory.HostMemory->Prop):let I:=fun x=>(Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yqr h x) /\J x in(forall x y,YlP x y ->J x ->J y) -> (forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->YdS x y(w2n kb)32 \/YdS x y(w2n(YD bs))52 ->J x ->J y) ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t.
Proof.
intros I Operand Buffer M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YgIF h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op((Pre&Motion) &Aux);split;[|exact(Operand x y Op Aux)].
exact(YiT7 h x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre Motion).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YXl List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as((Pre&Motion) &Aux).
destruct Pre as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Ylq x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB At))Ev)as Ex.
destruct(YH0 h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
2:{ destruct Eff as[S|W];[|exact(Buffer x z G D B W Aux)].
refine(Operand x z(conj G(conj D(conj B _)))Aux).
intros a EndA;apply S;intro Bad;pose proof(Yux ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia. }
destruct Eff as[S|W].
+refine(YiT7 h x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj G(conj D(conj B _))) (conj RT _)Motion).
*intros a EndA;apply S;intro Bad;pose proof(Yux ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia.
*exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+destruct(Ygla x z bs pl rows n bo arr tx log builder msg fence first ws item kb K88 KB Order Prefix G D B(or_intror W))as(_&_&_&_&Post).
split;[|exact(YiT6 h x z ws item(proj1 Prefix)(proj1 Post)Motion)].
split.
*refine(YJB x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(Y7o x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb K88 ltac:(lia)Before After G D B Early Rows).
++exact(YDR x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner(proj1 Order)Gap After G D B Block Rows).
Qed.
End QcUm.
Module QcUn.
Import Qda QOR QaC QcUm Qy9 Qvk QPE Qbb.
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
Import QbNm QbUY QbUb QbUw QbNi Qat QT Qao QaE QaU QQ Qa9 Qaq QJ QfL QN SiteTracker Qay Qbx.
Import QcTR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiTA(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r address lo:let J:=fun x:state 64 HostMemory.HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\Qda.account_snapshot h x bs tx in let I:=fun x=>(Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yqr h x) /\J x in mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YN site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t.
Proof.
intros J I M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YiT9 h t ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r J _ _ M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time).
- intros x y Op((reg& (rn&items&Facts) &Bound) &Snap).
split.
2:{ pose proof Facts as(_&_&_&_&RM&_).
pose proof Op as(_&D&B&W).
refine(Ycg h x y bs tx Snap(Y3u x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;exact(W p End). }
destruct(Yzk x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After Op(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Low).
exists next;split;[exists count,items;exact Result|exact Low].
- intros x y G D B W((reg& (rn&items&Facts) &Bound) &Snap).
split.
2:{ pose proof Facts as(_&_&_&_&RM&_).
refine(Ycg h x y bs tx Snap(Y3u x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe(proj1 Order)Gap);lia. }
assert(Post:YbK y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items).
{ destruct W as[Early|Block].
- exact(Y7o x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items kb K88 ltac:(lia)Before After G D B Early(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))).
- exact(YDR x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items(proj1 Order)Gap After G D B Block(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))). }
destruct Post as(next& (count&Result) &Low).
exists next;split;[exists count,items;exact Result|exact Low].
Qed.
End QcUn.
Module QcUo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFh Qat Qi5 Qb1 QT Qao QaE QQ Qa9 QcUI QfL QN Qay Qbx QcTR QcUk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Lemma YiTB(c t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws kb X:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfp c fl ev a b ->Ybi c ev msg ->Yal bs tx ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yjh c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjh t bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yqr origin c ->Yqr origin t).
Proof.
intros M Fr Ev Sk Car Links Order K88 Fit Before Gap After Run(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep).
pose proof(proj1(Ylq c ws bs item(proj1 Prefix)Place))as Low.
destruct(YiSM c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev fl a b v ws item kb first(n2w 0)address(w2n tx)inner M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run)as(_&Next&Cache&Placed&_&Keep&_).
split;[|intro origin;exact(YiT6 origin c t ws item(proj1 Prefix)(proj1 Cache))].
split;[exact(Keep X RT)|].
exists item,address,inner;exact(conj(conj Placed Cache)(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End QcUo.
Module QcUp.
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
Import Qjn Qat QT Qxm Qww Qao Qhq QaE QdI QQ Qa9 Qac Qaq QJ QcJt QfL Qud QcUo QN SiteTracker Qay Qbx.
Import QcTR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiTC(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache X site args body ls rt v:let builder:=BuilderKeyBuffer buf in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Yjh z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yqr origin x ->Yqr origin z).
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(Yhyl h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mx.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwR)as ->.
set(e:=set_locals ls(dec_clock x))in*.
refine(YiTB e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v ws kb X Mx Fr Name(All site x Lex) (YiU x e fl ev c d eq_refl Car)L Order Low Fit Before Gap After Run _).
exact(YAh x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
Qed.
End QcUp.
Module QcUq.
Import Qda.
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
Import Qjn Qxm Qww Qhq QdI Qac Qaq QJ QcJt Qud SiteTracker.
Import QFh Qat QT Qao QaE QQ Qa9 QcUI QfL QN Qay Qbx Qy9 QcUp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiTD(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache X site args body ls rt v:let builder:=BuilderKeyBuffer buf in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->Yjh x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall address lo,Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yj7 z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\Qda.account_snapshot x z bs tx.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(Yhyl h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mx.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwR)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros address lo Live.
destruct(YWL x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as(prior& (rn&items&Facts) &Bound).
destruct(YAh x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)as(_&item&_&_& (Place&Current) &_).
pose proof(proj1(Ylq e ws bs item(proj1 Current)Place))as Small.
destruct(YiSM e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws item kb first(n2w 0)address lo items Mx Fr Name(All site x Lex) (YiU x e fl ev c d eq_refl Car)L Order Current Small Place Low Fit Before Gap After(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Run)as(Snap& (next& (count&Result) &Floor) &_).
split;[|exact(Ycg x e z bs tx(Yd3 x x e bs tx eq_refl(Yji x bs tx))Snap)].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.
End QcUq.
Module QcUr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qjn Qb3 QbUY QbUb QbUw QbUc QFt QT Qcl Qao QaE QdL QAJ QdI QQ Qa9 Qaq Qeq Qab QcKj QcKX QcKz QN SiteTracker Qay Qbx Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiTE {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin:mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->let I:=fun x=>YAj x bs pl rows n bo arr tx log builder msg fence first kb origin in I h ->forall x site args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->I(set_locals ls(dec_clock x)).
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After I Init x site args ls Lex Here.
assert(Move:forall u z,Yl z=Yl u ->I u ->I z).
{ intros u z E((Ix&prior&address&lo&items&OK&Rows) &Q).
split.
- split;[exact(YdY u z bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(YcW u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E Rows).
- exact(Yi15 u z bs tx msg fence first origin(Ya3 u z bs tx msg fence first E)Q). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Whole:YlG opcode h I YYw).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yl u)u eq_refl Pre)as Ready.
apply(Move z(Yl z)eq_refl).
unfold YYw in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB Visit))Ev)as E.
destruct(YH0 h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yi16 bs pl rows n bo arr tx log builder msg fence first kb origin u z Low Fit Order Gap After G D B _(proj1 Ready)(proj2 Ready)).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yux ev ptr Fr Bad);lia.
- apply bool_decide_spec in Warm;subst f.
exact(Yi2O h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin q argv bdy ls0 rt v M Links Ev Fr Kb Low Fit Order All Cache Gap After Visit Call Ready En Run). }
exact(Move(Yl x) (set_locals ls(dec_clock x))eq_refl(proj1(YgHk h x I site args(proj1 M)(Move h(Yl h)eq_refl Init)Whole Lex Here))).
Qed.
End QcUr.
