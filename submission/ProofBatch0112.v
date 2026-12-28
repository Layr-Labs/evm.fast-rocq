From Candidate Require Import ProofBatch0079 ProofBatch0076 ProofBatch0074 ProofBatch0073 ProofBatch0057 ProofBatch0000 ProofBatch0015 ProofBatch0005 ProofBatch0023 ProofBatch0014 ProofBatch0070 ProofBatch0022 ProofBatch0047 ProofBatch0053 ProofBatch0068 ProofBatch0043 ProofBatch0042 ProofBatch0046 ProofBatch0006 ProofBatch0055 ProofBatch0001 ProofBatch0078 ProofBatch0111 ProofBatch0054 ProofBatch0009 ProofBatch0004 ProofBatch0060 ProofBatch0059 ProofBatch0065 ProofBatch0069 ProofBatch0104 ProofBatch0067 ProofBatch0035 ProofBatch0052 ProofBatch0011 ProofBatch0018 ProofBatch0051 ProofBatch0044 ProofBatch0013 ProofBatch0045 ProofBatch0077 ProofBatch0088 ProofBatch0041 ProofBatch0071 ProofBatch0030 ProofBatch0024 ProofBatch0038 ProofBatch0039 ProofBatch0072 ProofBatch0063 ProofBatch0049 ProofBatch0012 ProofBatch0029 ProofBatch0037 ProofBatch0008 ProofBatch0058 ProofBatch0028 ProofBatch0034 ProofBatch0003 ProofBatch0007 ProofBatch0016 ProofBatch0103 ProofBatch0026 ProofBatch0093 ProofBatch0096 ProofBatch0036 ProofBatch0050 ProofBatch0040 ProofBatch0075 ProofBatch0056 ProofBatch0062 ProofBatch0105 ProofBatch0027 ProofBatch0020 ProofBatch0019 ProofBatch0025 ProofBatch0080 ProofBatch0010 ProofBatch0033 ProofBatch0031 ProofBatch0061 ProofBatch0017 ProofBatch0032 ProofBatch0066 ProofBatch0089 ProofBatch0081 ProofBatch0083 ProofBatch0082 ProofBatch0090 ProofBatch0101 ProofBatch0095 ProofBatch0094 ProofBatch0084 ProofBatch0091 ProofBatch0092 ProofBatch0086 ProofBatch0085.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaUR.
Import QpS.
Import QU8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qat8 QaIS Qatv QaH Qaw QY Qas Qbn QU QbB Qh8 QjU QbZ Qfe QyC Qaf Qa7 QdL QgO Qaj QZ Q0M QatR Qbh QNN QJ.
Import alignment.
Import QaG9 QrB Qep Q1U QaIR QOr QaFr QaDN Qrx Qd0 Qcc Qap Qai QaY Qej.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import QaHa QaJB.
Import panLang.
Import QaSK QPC Qcu QfP Qah QKD QrB QNN Qar Qbj QaJ QlX Qdu Qbe Qbw QaS Qa2 QaM.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import Qhz Qui.
Import QIz QbI QaH Qar Qam Qad Qfy.
Import Qap1.
Import QvG.
Import QaXX.

 
Theorem indexed_account_scan_loop_carry input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let Inv2:=fun u=>Inv u /\Carry u in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b scan_loop first_head ->state_frame first_head=state_frame b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock z ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
Carry b ->evaluate(scan_loop,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Build)as OutB.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0 & Inc0 & Strong & Mark0);pose proof(registered_scan_with_tables b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Strong))as Init.
destruct(proj1 Init)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Row & _).
destruct(row_binding_member b tx tx_rows fs (Build_record_table 16 20 24 32) Row (or_intror(or_introl eq_refl)))
as(pre & item & post & _ & (Cell & _)).
assert(Frame:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E (((X & Inc & Tu & Mk) & Su) & Dsc & W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(account_workspace_frame u v bs tx buf arr msg owns X E Mk)];exact(indexed_account_scan_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(index_separation_same_frame u v msg E Su)]|].
exact(scan_observations_trans b u v tx wanted(conj Dsc W)(scan_observations_same_frame u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(Frame2:forall u v,state_frame v=state_frame u ->Inv2 u ->Inv2 v)by(intros u v E [I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(state_frame first_head)).
{ apply(Frame b _ (eq_trans(Id first_head)Entry));exact(conj(conj (ex_intro _ X0(conj Inc0(conj Strong Mark0))) Stable)(scan_observations_same_frame b b tx wanted eq_refl)). }
assert(Start2:Inv2(state_frame first_head))by(exact(conj Start(CF b _ (eq_trans(Id first_head)Entry) Cb0))).
assert(Step:normal_frame scan_loop first_head Inv2 account_scan_body).
{ intros x u r It Ev Normal [Prior CPrior].
pose proof(CF _ x (eq_sym(Id x)) CPrior)as CPx.
pose proof(falls_through_sound account_scan_body account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x (eq_sym(Id x)) Prior)as((Tx & Sx) & Dsc & W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(captured_account_write_table b x tx (table_address item) Cb Ts Cell At)as Saved.
assert(Capture:forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw).
{ intros aw Arg;unfold has_word in Saved,Arg;rewrite Saved in Arg;injection Arg as <-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)builder_key=Some(ValWord buf)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 builder_key_checks) _ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(output_descendant_nibble_origin input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(reached_return_time _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(initialized_indexed_account_scan_iteration_carry input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia) CF (LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx) CPx Ev)as((End & Du & Wu) & Cu).
apply(Frame2 u _ (Id u));exact(conj(conj End(scan_observations_trans b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z (eq_sym(Id z))).
exact(normal_frame_loop scan_loop first_head Inv2 outer_guard account_scan_body Step first_head z None (reached_root _ _) Run Logic.I Start2).
Qed.
End QaUR.

Module QaVD.
Import QpS.
Import QU8.
Import Qap1 QXf Q1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qat8 QaIS Qatv QaH Qaw QY Qas Qbn QU QbB Qh8 QjU QbZ Qfe QyC Qaf Qa7 QdL QgO Qaj QZ Q0M QatR Qbh QNN QJ.
Import alignment.
Import QaG9 QrB Qep Q1U QaIR QOr QaFr QaDN Qrx Qd0 Qcc Qap Qai QaY Qej.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import QaHa QaJB.
Import panLang.
Import QaSK QPC Qcu QfP Qah QKD QrB QNN Qbj QaJ QlX Qdu Qbe Qbw QaS Qa2 QaM.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import QwB QGi.
Import Qui Qhz QIz QbI QaH Qar Qam Qad Qfy.
Import QvG.
Import QaUR.

 
Theorem builder_indexed_account_storage_handoff_carry input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
(forall u v,state_frame v=state_frame u ->Carry u ->Carry v) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
(forall x,reached builder_incorporation_call b account_scan_body x ->(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(state_frame caller) ->InvX x(state_frame fin) ->Carry(state_frame caller) ->Carry(state_frame fin)) ->
Carry b ->
evaluate(builder_incorporation_call,b)=(None,final) ->
exists mid,reached builder_incorporation_call b storage_outer_tail mid /\(Inv mid /\Carry mid) /\
(withdrawal_empty_outer mid ->state_frame final=state_frame mid) /\exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build)))as C.
destruct(builder_account_and_storage_stages b final C Run)as(first_head & mid & Visit & Entry & Loop & Tail & Empty & Last).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(indexed_account_scan_loop_carry input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia) CF LV LI LC Cb0 Loop).
Qed.
End QaVD.

Module Qbln.
Import ProtectedGlobal.
Import QdE.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import QaVx QFI Qrx.
Import Qa1W QaKB QaQG QVH Qd0 Qh8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import alignment.
Import Qep Q1U QaO1 Qa4s.
Import QrB Qa8o.
Import QaJ QaS QayB Qbfa QbU Qbd Qas QZ.
Import QU8 Qa91 Qui Qhz.
Import Qavv Qa4d Qye.
Import Qay1 QFL Qu7 QaAJ QaFv QHx Qtp QbE Qbc4 Qa92 QbgY.
Import QYn Qh1 Qjm QaX.

 
Theorem account_index_keeps input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret (X:word 64->N->Prop) prefix (K:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y u dir packet) /\ named_storage_index_span u dir buf /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory en)tx 40 /\storage_index_origin en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x index_body en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered en bs X ->Reg en X ->
aligned 3 buf ->index_message_separation en msg ->(forall h b len,heap_ptr_at en h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->segment_apart b len buf 64) ->
(forall h r,heap_ptr_at en h ->reusable_instance_ready en h r ->gas_cell en bs 72=Word(table_address r) ->apart_from K r) ->
(forall h r,heap_ptr_at en h ->instance_ready en h r ->FLOOKUP(globals en)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->owns_kept K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns X) /\account_index_tables_covered a bs X /\index_message_separation a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en /\be a=be en /\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,state_frame v=state_frame u ->Reg u Y ->Reg v Y).
{ intros u v Y E (T & Span & S & W & OrU);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(named_storage_span_frame u v dir buf E Span)(conj(scan_index_separation_frame u v bs E S)(conj (eq_trans (f_equal(fun z=>load_table(memory z)tx 40) E) W)(storage_index_origin_trans en u v OrU(storage_index_origin_frame u v E))))). }
assert(Fr:forall a b,state_frame b=state_frame a ->Pre a ->Pre b).
{ intros a b E (T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns X E(Cx Ce))(conj(account_index_covered_frame a b bs X E Mk)(index_separation_same_frame a b msg E A)))). }
assert(SameFr:forall a b,state_frame b=state_frame a ->Same a ->Same b).
{ intros a b E (G & Dm & Bm & Mm);split;[intro gk;change(FLOOKUP(globals(state_frame b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(state_frame b)=memaddrs en);rewrite E;exact Dm|split;[change(be(state_frame b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(state_frame b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
 
pose proof Initial as(Ren & SpanEn & SepEn & _ & _).
pose proof(proj1 Ren)as(hen & os & fs & ws & Hen & _ & Mx & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & _).
destruct(row_binding_member en bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,instance_segments q c w ->segment_apart c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold segment_apart in *;lia. }
destruct(proj2 Ren)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & _ & ReadyAI & _ & BufAI & _).
assert(hc=hen)by(unfold heap_ptr_at in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a ->
(forall h b len,heap_ptr_at a h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) /\
(forall h r,heap_ptr_at a h ->reusable_instance_ready a h r ->gas_cell a bs 72=Word(table_address r) ->apart_from K r) /\
(forall h r,heap_ptr_at a h ->instance_ready a h r ->FLOOKUP(globals a)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r)).
{ intros a (Ga & Da & Ba & Ma).
assert(HA:forall h,heap_ptr_at a h ->h=hen)by(intros h H;unfold heap_ptr_at in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq & Wq & Wideq & Cq).
assert(Rqa:reusable_instance_ready a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(reusable_contents_frame en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:gas_cell a bs 72=gas_cell en bs 72).
{ unfold gas_cell;apply Ma;rewrite frame_slot_offset by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(reusable_address_unique a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(gas_cell en bs 72=Word(table_address q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La & Wa & Widea & Ca).
assert(Raa:instance_ready a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(table_contents_frame en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold segment_apart in A;destruct C;lia. }
assert(r=ai).
{ apply(reusable_address_unique a hen hen r ai(fresh_instance_is_reusable a hen r R)(fresh_instance_is_reusable a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }

cut(owns_kept K en(state_frame t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(builder_index_miss_post false en buf(fun a=>Pre a /\Same a)(fun a=>owns_kept K en a)_ Me _ _ t ret KB
(conj(Fr en _ (Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _ (Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a (_ & (_ & _ & _ & Ma)) b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold segment_apart in A;destruct C;lia.
- intros p a b Piece Reach Key Ev (Ta & Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev)as(Loc & Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _ (Id b));destruct(SameFr (state_frame a)a (eq_sym(Id a))Sa0)as(Ga & Da & Ba & Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db & _ & Bb & _).
split;[intro gk;rewrite <-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _ (routine_keeps_global_sound gk 5) p _ a b _ (proj1 Ma) Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _ (Id b));destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(account_index_key_indexed_scan a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(account_key_keeps_index_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:scan_index_separation b bs).
{ apply(scan_index_separation_from_coverage a b bs Origin);[|exact(block_pointer_from_runtime b bs tx msg fence first owns (proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))).
refine(conj Rb(conj _ (conj Cb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Sa Ev)))).
intro Ce;exact(account_index_key_lookup_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Ev(Trk Ce)).
- intros a b v Reach Key (Ta & Sa0) Ev.
pose proof(SameFr (state_frame a)a (eq_sym(Id a))Sa0)as Sa.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1(proj1 Initial)) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib))by(rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en (builder_read_bind false)a)in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr (state_frame a)a (eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa1).
pose proof(Moved a Sa)as(MB & M72 & MAI).
pose proof(account_miss_keeps input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide (fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N)) Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold segment_apart in A;destruct C;lia.
Qed.
End Qbln.

Module Qa51.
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
Import Qtp.
Import QHx.
Import QFL.
Import Qep.
Import Qai.
Import Qap.
Import Qcc.
Import Qd0.
Import QZh.
Import Qlf.
Import Qak.
Import Qaz.
Import QbG.
Import Qbn.
Import Qh1.
Import QbE.
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI Qhz Qui Qat9 QaBx.
Import QaX Qu7 Qyq.
Example vector_storage_index_closed:forallb(Qah.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import QvG QKa Qtd QaRA Qhz QaQ QgZ QdK Qbe.

 
Lemma registered_fresh72 {F}(v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:
registered_scan_with v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
forall h r,heap_ptr_at v h ->reusable_instance_ready v h r ->table_address r=load_table(memory v)bs 72 ->instance_ready v h r.
Proof.
intros(_ & hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & _) h r H R E.
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(row_binding_member v bs _ old account_index_table B ltac:(apply List.in_or_app;right;now left))as(pre & q & post & Eq & ((_ & Gq) & _)).
assert(Iq:List.In q old)by(rewrite Eq;apply List.in_elt).
assert(O:record_offset account_index_table=72)by(vm_compute;reflexivity).
rewrite O in Gq.
pose proof(Strong q(List.in_or_app _ _ _(or_introl Iq))(or_introl Iq))as Rq.
assert(r=q).
{ apply(reusable_address_unique v hp hp r q R(fresh_instance_is_reusable v hp q Rq)).
rewrite E;change(theWord(gas_cell v bs 72)=table_address q);rewrite Gq;reflexivity. }
subst r;exact Rq.
Qed.

 



Import SourceSemantics.
Import QaNw QakZ Qfy Qa6 Qap1 QpS Qbh.

 



Import QU8 QaTR Qbln Qcf QbR Qcv Qax Qf2 QgR QdE QiI.

 
End Qa51.

Module Qagq.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Q2o QaH QaG QbL Qup QNE Qad Qby QbV QJ6 QaBv QY Qae QaD Qar Qam.
Open Scope N_scope.

Lemma stable_headers_keep_storage_peers {F}(s t:state 64 F)bs bo buf X hp r ix:
builder_storage_peer_facts s bs bo buf X ->heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready s hp ix ->
gas_cell t bs 72=gas_cell s bs 72 ->FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall a,contained_word(table_address r)88 a ->memory t a=memory s a) ->
(forall a,contained_word(table_address ix)88 a ->memory t a=memory s a) ->
(forall h,heap_ptr_at t h ->forall b len,X b len ->w2n b+len<=w2n h) ->
builder_storage_peer_facts t bs bo buf X.
Proof.
intros Geometry H Ret Name W R Field Index Hr Hi Bound.
destruct(Geometry hp r ix H Ret Name W R)as(Old & Buf & AR & AI).
pose proof Ret as(_ & Slot & _ & _ & _ & Rr & _).
intros top q ni Pt Read N _ Rt.
destruct Read as(_ & TSlot & _ & _ & _ & Rq & _).
assert(A:table_address q=table_address r).
{ pose proof(proj2 TSlot)as T;rewrite Field,(proj2 Slot)in T;now injection T. }
assert(B:table_address ni=table_address ix)by(rewrite Index,Name in N;now injection N).
pose proof(unchanged_row_header_identity s t hp top r q Rr Rq A Hr)as ->.
pose proof(unchanged_row_header_identity s t hp top ix ni(fresh_instance_is_reusable s hp ix R)(fresh_instance_is_reusable t top ni Rt)B Hi)as ->.
split;[|exact(conj Buf(conj AR AI))].
intros b len Part;specialize(Old b len Part);specialize(Bound top Pt b len Part);lia.
Qed.


Import Qac Qaxj QacP QN QT QJ.

Lemma builder_storage_peer_frame {F}(s t:state 64 F)bs bo buf X:
state_frame t=state_frame s ->builder_storage_peer_facts s bs bo buf X ->
builder_storage_peer_facts t bs bo buf X.
Proof.
intros Frame Facts hp r ix Heap Read Name Width Ready.
apply(Facts hp r ix).
- change(heap_ptr_at(state_frame s)hp);rewrite <-Frame;exact Heap.
- exact(retained_read_row_frame t s hp bo bo bs r (eq_sym Frame) Read).
- change(FLOOKUP(globals(state_frame s))(builder_index_name true)=Some(ValWord(table_address ix)));rewrite <-Frame;exact Name.
- exact Width.
- exact(ready_frame t s hp ix (eq_sym Frame) Ready).
Qed.
End Qagq.

Module QaJ8.
Import QIl Qdh.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6 Qaj.
Import QvG Qtp QHx Qay1 QclT QaAJ QbE Qh1.
Import Qth Qaa2 Qagq Qup Q2o Qu7 Qui QlV.
Theorem indexed_storage_peers_after_writer {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X (Extra:word 64->N->Prop):
let Reg:=fun u=>registered_scan_with u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(indexed_storage_scan_ownership X u dir packet) in
Reg s ->Reg t ->account_scan_workspace s bs tx buf arr msg owns X ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
named_storage_index_covered s X ->(forall b len,Extra b len ->X b len) ->
builder_storage_peer_facts s bs bo buf Extra ->owns_kept X s t ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
builder_storage_peer_facts t bs bo buf Extra.
Proof.
intros Reg Rs Rt Work Order Floor L Before Fit Named Cover Peers Kept Name.
destruct(indexed_storage_workspace_layout s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X Rs Work Order Floor L Before Fit)
as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Ni & Size & (Ri & _) & H & _ & _ & _ & _ & _ & Bind & Ready & _ & _ & _ & _ & _ & Ret & _).
pose proof Work as(_ & _ & _ & Index & Lookup).
pose proof(proj1 Rs)as(h & os & fs & ws & Hh & _ & _ & _ & Tx & _ & _ & _ & _ & _ & B & T & W & Group & _).
specialize(Lookup h os fs ws Hh B T W Group).
apply(stable_headers_keep_storage_peers s t bs bo buf Extra hp r ix Peers H Ret Ni Size Ri);[|exact Name| | |].
- unfold gas_cell;destruct(Lookup (bs+n2w 72)%w ltac:(left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia))as(b & len & O & C);exact(Kept b len _ O C).
- intros a C;apply(Kept (table_address r)88 a);[exact(Index hp r H Ready(or_introl(proj2 Bind))_ _ (or_introl(conj eq_refl eq_refl)))|exact C].
- intros a C;apply(Kept (table_address ix)88 a);[exact(Named hp ix H Ni Ri _ _ (or_introl(conj eq_refl eq_refl)))|exact C].
- intros ht Pt b len Part.
destruct Rt as(_ & h0 & pts & recs & zs & old & fresh & idx & P & Dir0 & B0 & T0 & G0 & Strong0 & Sep0 & Name0 & Width0 & Start0 & Ready0 & IXapart & Scratch & SI & Floor0 & Limit & Regions & (Heat & (origin0 & registry0 & reg0 & ((St & XS & Frozen) & _) & _) & index0 & _) & IX).
unfold heap_ptr_at in Pt,P;rewrite P in Pt;injection Pt as <-.
exact(proj1(proj2(proj2(XS b len(Cover b len Part))))).
Qed.
End QaJ8.

Module Qb5z.
Import QIl Qdh.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6 Qaj.
Theorem storage_workspace_word_frame {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall b len a,X b len ->contained_word b len a ->memory t a=memory s a) ->
account_scan_workspace t bs tx buf arr msg owns X.
Proof.
intros (Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest) ((Key & Mark) & Buf & Prefix & Index & Cover) Dom Byte NameEq Keep.
assert(Frame:forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros os fs ws Bl Tr Warm Gr a C;destruct(Cover hp os fs ws H Bl Tr Warm Gr a C)as(p & k & A & S);exact(Keep p k a A S). }
pose proof(lookup_coverage_return s t bs tx msg fence first hp hp owns X Runtime H(N.le_refl _)Dom Byte Cover Frame)as Cf.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Warm & Gr & Recover).
pose proof(Frame os fs ws Bl Tr Warm Gr)as Words.
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
set(spec:=Build_record_table 40 52 56 8);assert(Mem:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec T Mem)as(xs & r & ys & Eq & Slot & W & Str).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G r InR))as R.
pose proof(proj2 Slot)as Field;change(gas_cell s tx 40=Word(table_address r))in Field.
assert(F40:gas_cell t tx 40=gas_cell s tx 40).
{ unfold gas_cell;apply Words;right;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
assert(Mk:protected_account_read_mark t bs tx X).
{ split;[exact Key|];intros top q Pt Q SlotT;assert(E:table_address q=table_address r)by congruence.
assert(Same:q=r)by(apply(unchanged_row_header_identity s t hp top r q R Q E);intros a C;exact(Keep _ _ a(Mark hp r H R Field _ _ (or_introl(conj eq_refl eq_refl)))C)).
subst q;exact(Mark hp r H R Field). }
refine(conj Mk(conj Buf(conj Prefix(conj _ Cf)))).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table B Member)as(xs0 & row & ys0 & Er & Bound & _).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:instance_ready s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
eapply(account_index_covered_words s t hp bs row ix X);[exact H|exact Rdy|exact Ready|exact(proj2 Bound)|exact Name| |exact NameEq| | |exact Index].
- unfold gas_cell;apply Words;left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia.
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _ (or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _ (or_introl(conj eq_refl eq_refl)))C).
Qed.
End Qb5z.

Module QdsT.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import QO5 QlV QIk QaBn Qcg QCq QQm Qia QbI Qtj Qo9.
Lemma storage_remove_list_footprint {F}(s:state 64 F)hp R out l(frame:heap_assertion):
storage_regions_inv s hp R out ->R l 24 ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w 40) ->
(forall a,cells frame a ->forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
removal_list_layout s frame.
Proof.
intros(Below & Data & Disj & Formed & Ro & H & Al & Limit) Rl L W Apart.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as((L0 & L8 & L16) & UsedLe & Slots & _ & Before & SepL & (_ & DLim)).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1 & L2 & L3);destruct(Below data(slots*40)Rd)as(D1 & D2 & D3).
pose proof(w2n_lt hp)as Top.
exists l,data,used,40;split;[exact L|split;[exact W|split;[exact L0|split;[exact L8|]]]].
split;[lia|split;[change(72<18446744073709551616);lia|split;[nia|]]].
intros a Cell;pose proof(Apart a Cell l 24 Rl)as Header;pose proof(Apart a Cell data(slots*40)Rd)as Array.
split;[intros ->;rewrite frame_slot_offset in Header by lia;lia|nia].
Qed.
End QdsT.

Module QdsU.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QlV QdsT Qia QaG.
Theorem storage_lookup_remove_old_word {F} X(s0 s z:state 64 F) rows rec0 r heap R out key idx ret a:
let tab:=table_address r in
xgroup_inv X s0 s heap rows R out ->rows rec0 r ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
(forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->~instance_cell r a ->
evaluate(remove_lookup,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I Avoid Apart Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")tab)by reflexivity.
assert(Ke:has_word en(strlit "key")key)by reflexivity.
assert(Ien:xgroup_inv X s0 en heap rows R out)by(apply(xinv_frame X s0 s);[reflexivity|exact Inv]).
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by(apply(xinv_frame X s0 s);[exact F1|exact Inv]).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:state_frame u1=state_frame s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(return_frame _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returning_sequence remove_call _ _ _ _ eq_refl Tail)as(u2 & Cl & Rest).
destruct(call_none _ _ _ _ Cl)as(b2 & ls2 & rt2 & v2 & z2 & Entry & Body & ->).
pose proof Entry as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2;
[injection Look2 as <- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:outer_values en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(linked_outer_values en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity) Row Owned). }
rewrite Hit in Get.
pose proof(outer_hit_owned en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in * end.
assert(Ie2:xgroup_inv X s0 en2 heap rows R out)by(apply(xinv_frame X s0 s1);[reflexivity|exact I1]).
pose proof(xgroup_inv_list_remove X s0 en2 z2 heap rows R out x v2 Ie2 Rx(proj1 M1)eq_refl eq_refl Body)as I2.
assert(Kept:memory z2 a=memory s a).
{ pose proof(storage_remove_list_footprint en2 heap R out x(word_points_to a(memory s a))(proj2 Ie2)Rx eq_refl eq_refl
(fun p Eq=>ltac:(change(p=a)in Eq;subst p;exact Avoid)))as(l0 & data & n & width & Ll & Ww & L0 & L8 & Pos & Small & Fit & Ex).
destruct(Ex a eq_refl)as(Hd & Ar).
pose proof(builder_remove_list_frame en2 z2 l0 data n width v2(proj1 M1)Ll Ww L0 L8 Pos Small Fit Body a Hd Ar)as E.
exact(eq_trans E(f_equal(fun z=>memory z a)F1)). }
destruct(evaluate_invariants _ _ _ _ Body)as(_ & _ & _ & _ & _ & _ & C2 & _).
set(w2:=set_locals(locals s1)z2)in *.
assert(Iw:xgroup_inv X s0 w2 heap rows R out)by(apply(xinv_frame X s0 z2);[reflexivity|exact I2]).
assert(Cw:code w2=guest_table)by(change(code z2=guest_table);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
assert(W2Kept:memory w2 a=memory s a)by exact Kept. clearbody w2.
destruct(returning_sequence remove_drop _ _ _ _ eq_refl Rest)as(u3 & Dr & Rt).
rewrite(return_state _ _ _ _ Rt);change(memory u3 a=memory s a).
unfold remove_drop in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3 & ls3 & rt3 & v3 & z3 & Entry3 & Body3 & ->).
pose proof Entry3 as(vs3 & Args3 & Look3 & _).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as <-.
destruct del_decl as(ps & Dd & ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in * end.
assert(Ie3:xgroup_inv X s0 en3 heap rows R out)by(apply(xinv_frame X s0 w2);[reflexivity|exact Iw]).
pose proof Ie3 as(((Gr & _) & _) & _);destruct(Gr rec0 r H0)as(_ & _ & (_ & Ready & _) & _).
exact(eq_trans(runtime_delete_writes en3 z3 r heap v3(proj1 Ready)Cw eq_refl Body3 a Apart)W2Kept).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as <-;exact W2Kept.
Qed.
End QdsU.

Module Qa93.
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
Import QN QT QU Qcy Qfo QZ QaI QaU QaA Qau QaC QmI Qa9 QbQ.
Import QZJ Qcu QfP QaZ QYv.
Import QY Qaj Qci QJD Qdb.
Import Qah Qad Qae QaG Qam Qfq Qzj Qo4 Qaft.
Import QOR QPd.
Import QO5 Qaf2 Qo9 QO4.
Import alignment.
Import Qar Qb2 Qoy QYP QAU QRF Qia Qi4 Qd4 Qeh QaX QAY QfT Qh9.

Import Qfq Qo9 QKI.
Import Qqw Qzj Qo4 Qtf QdA Qba QWS QafK QadH Qbw.
Import Qe8 Qg7 Qei QcU Qj4 QkQ Qjb QcF Qe9.
Import QwK QcV QaD QaeA Qaf QbB QG.
Import Qf3 QhE Quq QR7 Qafe.

Import Qhw.

Import QN QT QU QY QZ Qae QQ Qad Qac QaC QaI QaU.
Import Qat QaA Qeu Qgf QJ QaG Qam QbI Qq5 QO1 QCE Qcg.
Import QQ9 QmP Qb9 QmI QOR Qafu QO4 QPd QRv.
Import SourceSemantics.
Import extra.
Import Qhw Qcu QCE Qgf QaA QmI QO1 Qq5.

Import Qei.
Import Qafv.
Import QkB Qg4 QdT QaP QlT Qoy.



Import Q0p.

Import QaF QaN Qq8 Qkb QgE QdD Qm4 Qfv QfS QaB Qkw Qa8.
Import Qaq QcS Qhl Qjp QgX Qi6 Qhj QjT QpD QqY Qdt QlF.
Import QsI QCy QF3 Qa1 Qgz Q1i Qaep Qsy QiW QVr Qaa6.
Import QVG Qib Qjx QUn QafG Qt7 Qfz QlJ QeQ QacM QSO Qrs.
Import QU3 QBV QUF QhP QWv QC2 QV5 QYg QYh QZs.
Import QEC QUG QjW QSs QSi Q4F QkG Qjo QadU QacL QYM.
Import QCq Q2m QXJ QafV QagQ QahO QsT QZT Qag7 QahP Qahv.
Import Qaip QagP QahT QKC Qair Qac2 Qais Q0A Qpd Q3f.
Import Qaiq Qait QKO QGM QpI QkN QJQ QJg QJW.
Import Qqc QJ2 Qtz QFd Qft Qeb QH1 QJL QKb Qoa QJX QKF.
Import QaH QKB Qg0 Qaw Qa2 QH3 QK8 QKi Qvc Qab1.
Import QPA Q6t QagA Qaha Qahb Qact Qac3 Qaia QPo Qaib QagB.
Import Q5H Q0Y QrN QNA QGG QSg QVP.
Import QNT QvA QahU QeE Qjz QaiQ Qaie Q8W QB4 QFn.
Import Q8B Q6L QIS QOE QaiG QagR Qaid QNt QNu.
Import QLn QNS QN6 QNZ Qlz QwG QOP Qbh Q14 QahB.
Import Q5U Qb9 QaJ.

Import Qag Qce QaM QbP QeY Qdj QcD Qbs Qch Qjd Qai QbJ.
Import Qga QfH QbZ Qaa QjF Qj7 Qj8 QjG Qg9 Qie.
Import QcH QhO Qg5 Qj9 QjO Qkg Qgi QiN QjN Qki.
Import Qkj QjQ QcT QkU Qln Qrf Qbx QjE Qqv Qoi.
Import QiM.
Import Q2p QIk.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QlV QdsU Qia.
Theorem storage_remove_old_word {F} X(s0 s z:state 64 F) rows heap R out acc addr key idx ret a:
xgroup_inv X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->
outer_values s acc(fun rec=>exists r,rows rec r) ->
has_word s(strlit "addr")addr ->has_word s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
(forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->(forall rec r,rows rec r ->~instance_cell r a) ->
evaluate(function_body guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros Inv M Acc Outer A K I Avoid Apart Run.
rewrite remove_body_exact in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=guest_table)by exact(proj1 M).
assert(Te:has_word en(strlit "t")acc)by reflexivity.
assert(Ke:has_word en(strlit "key")addr)by reflexivity.
pose proof(get_return_frame en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:state_frame s1=state_frame s)by(transitivity(state_frame z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(state_frame s1));rewrite F1;exact M).
assert(I1:xgroup_inv X s0 s1 heap rows R out)by(apply(xinv_frame X s0 s);[exact F1|exact Inv]).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply local_at_set).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite local_after_set by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:state_frame u1=state_frame s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(return_frame _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(lookup_return_value en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(return_not_none _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv & last & Read & Rest & ->).
change(memory last a=memory s a).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(outer_hit_owned en z1 acc addr rec _ Cen Te Ke Outer Get)as(r & Hr).
pose proof I1 as(((Rows & _) & _) & _);destruct(Rows rec r Hr)as(Gr & Mr & _).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as <-.
set(s2:=set_var(strlit "t")(ValWord(table_address r))s1)in *.
assert(I2:xgroup_inv X s0 s2 heap rows R out)by(apply(xinv_frame X s0 s1);[reflexivity|exact I1]).
assert(T2:has_word s2(strlit "t")(table_address r))by(unfold has_word,s2;apply local_at_set).
assert(K2:has_word s2(strlit "slot")key)by(unfold has_word,s2;rewrite local_after_set,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite local_after_set,Os1 by discriminate;exact I).
exact(eq_trans(storage_lookup_remove_old_word X s0 s2 _ rows rec r heap R out key idx ret a I2 Hr M1 T2 K2 I2' Avoid(Apart rec r Hr)Rest)(f_equal(fun st=>memory st a)F1)).
Qed.
End Qa93.

Module QaRM.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qv4 Qse Qde Qtj Qcw QkV Qnt QlV QlN Qa93 QQ QN QT QU QY QaD Qar Qia Qam QO5 QhT QJ QfI Qae Qaf.
Open Scope N_scope.
Theorem private_storage_remove_directory {F} X(origin s t:state 64 F)hp rows R out dir parts records zones key slot idx ret:
xgroup_inv X origin s hp rows R out ->accounts_inv s hp dir rows R X ->private_storage_apart rows R records zones ->
catalog_directory s hp dir parts records zones ->mapped s ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
evaluate(function_body guestFn_remove_storage_write,s)=(Some(panSem.Return ret),t) ->
catalog_directory t hp dir parts records zones /\xgroup_inv X origin t hp rows R out /\accounts_inv t hp dir rows R X.
Proof.
intros Group Accounts Apart Dir M A K I Name Run.
destruct(xgroup_remove_with_accounts X origin s t hp rows R out dir key slot idx ret Group Accounts M A K I Run)as(Final & Out).
split;[|exact(conj Final Out)].
pose proof(proj2 Final)as(_ & _ & _ & _ & _ & H & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
apply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M D Be H (N.le_refl _) (or_introl eq_refl)Name).
intros b n Piece a W.
destruct Accounts as(Acc & _ & Owner).
assert(Away:forall c k,(R c k \/exists p q,rows p q /\instance_segments q c k) ->segment_apart b n c k).
{ intros c k Src;destruct Piece as[Tab|[(Known & ->)|(ad & kind & Known & Off & ->)]].
- apply(account_table_piece_apart s hp dir (prot_regions rows R X)(acc_vals rows)parts b n c k Owner Tab).
destruct Src as[L|(p & q & O & Sg)];[left;exact L|right;right;exists p,q;auto].
- exact(proj1(Apart c k Src)b Known).
- destruct(catalog_header_cover s hp parts records zones ad kind b (proj2(proj2(proj2(proj2(proj2 Dir)))))Known Off)as(v & len & Z & Start & End).
destruct(proj2(Apart c k Src)v len(ex_intro _ ad(ex_intro _ kind(conj Known Z))));unfold segment_apart;lia. }
refine(storage_remove_old_word X origin s t rows hp R out dir key slot idx ret a Group M Acc (accounts_outer s hp dir rows R X Owner) A K I _ _ Run).
- intros c k S;pose proof(Away c k(or_introl S));unfold segment_apart,contained_word in *;lia.
- intros p q Member(c & k & Seg & Cell);pose proof(Away c k(or_intror(ex_intro _ p(ex_intro _ q(conj Member Seg)))));unfold segment_apart,contained_word in *;lia.
Qed.
End QaRM.

Module QbqI.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Local Abbreviation remove_body := (function_body guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12 [strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:
forallb(fun k=>forallb(Qah.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member remove_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qa93 Qnt QlV QaER QaX.
End QbqI.

Module QaWF.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ Qakv QG QfI QdI Qds.
Local Abbreviation remove_body := (function_body guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12 [strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:
forallb(fun k=>forallb(Qah.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member remove_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qui Qhz QaLW QaRM QbqI QlN Qnt QlV Qse Qh8 QfI.
End QaWF.

Module Qblo.
Import Qh8.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ Qakv QG QfI QdI Qds.
Import QpS Qb5z Qui QaWF Qhz Qap1 QaES.
Lemma workspace_scan_input {F}(s:state 64 F)bs tx buf arr msg owns X lo a:
account_scan_workspace s bs tx buf arr msg owns X ->
w2n bs<=w2n arr+128 ->index_scan_word owns lo bs arr buf a ->
exists b n,X b n /\contained_word b n a.
Proof.
intros (_ & _ & Prefix & _) Order (Low & Start & End & _).
exists(n2w 88),(w2n arr+128-88);split;[exact Prefix|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qblo.

Module Qbjd.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QasT Qar Qbj QaX.
Import Qyq QvG Qtp Qh1.
Lemma writer_preserves_catalog_instance {F}(s t:state 64 F)hp top parts records zones more rs zs ix (X:word 64->N->Prop):
catalog_instance s hp parts records zones ix ->(forall b n,instance_segments ix b n ->X b n) ->
directory_growth hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
catalog_instance t top more rs zs ix.
Proof.
intros(R & Prot) Cov Growth Hi Dom Byte Keep;split.
- destruct R as(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes ix)_ Live Hi Width eq_refl Dom Byte).
intros b n a P C;exact(Keep b n a(Cov b n P)C).
- intros b n P;exact(catalog_protected_region_after_growth hp parts records zones more rs zs b n (Prot b n P)(proj2(instance_span s hp ix b n R P)) Growth).
Qed.
End Qbjd.

Module QaB6.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ Qakv QG QfI QdI Qds.
Local Abbreviation add_body := (function_body guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QRv.loc "ad";Const(n2w 0)]))write_lookup).
Local Definition add_names:=Eval vm_compute in grow_preparation 18 [strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:
forallb(fun k=>forallb(Qah.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member add_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbbe Qde QavR QfI Qnt.
Import Qbbf Qse Qhz.
Import QaLW QaLX.
Import Qbjd Qu7 QvG Qyq.
Local Example storage_add_keeps_true_index:
forallb(Qah.entry_ok(builder_index_name true)add_member)(functions guestAst)=true /\keeps_key(builder_index_name true)add_member add_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem indexed_storage_add_preserves_ownership {F}(initial s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership X u dir packet) in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial add_body s ->
Tables s ->named_storage_index_covered s X ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
(forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
owned_query 20 X key ->owned_query 32 X slot ->
(exists outer,gas_cell s tx 32=Word outer /\indexed_row_key s outer key) ->

evaluate(add_body,s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables M Base At EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape (Fit & Q) (_ & Qs) KeyOwned Run.
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (origin & src & R & Before & AI & _) & _) & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.

destruct(xgroup_add_storage_any X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)
as(top & rows' & R' & Grow & _ & _ & After & _).
assert(Words:forall b n a,X b n ->contained_word b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n top<=w2n heap_limit)by lia.
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof add_keys as All;apply List.forallb_forall with(x:=k) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (add_body,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_add_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split;[split|split].
- refine(registered_scan_transports_witness s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _ (fun ix=>Ic hp ix H) Names D Byte Words).
intros parts records zones old fresh ((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI) Dir B T Group Sep.
destruct KeyOwned as(outer & SlotField & Indexed).
set(spec:=Build_record_table 32 20 24 8).
destruct(row_binding_member s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs & peer & ys & Eq & (_ & Field) & Width & Stride).
change(gas_cell s tx 32=Word(table_address peer))in Field;rewrite SlotField in Field;injection Field as ->.
assert(Member:List.In peer fresh)by(rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group peer(in_or_app _ _ _ (or_intror Member))))as Ready.
destruct(indexed_row_key_owned s hp peer key Ready Indexed)as(_ & Read).
change(table_bytes peer=20)in Width;rewrite Width in Read.
assert(Qc:forall a,query_words key 20 a ->exists b n,parts b n /\contained_word b n a).
{ intros a A;destruct(Read a A)as(b & k & Seg & Cell);destruct(Sep peer(in_or_app _ _ _ (or_intror Member))b k Seg)as((p & len & Known & Low & High) & _).
exists p,len;split;[exact Known|unfold contained_word in *;lia]. }
destruct(storage_add_returns_private_group X initial other s t hp registry regions packet dir key slot idx nv ret parts records zones M Base At Before2 AI2 Dir Ad Sl Id V Shape Fit Q Qc Qs
Sites Run)as(h & more & rs & zs & reg' & owners' & Le & Step & End & Sep' & Live & Owner).
pose proof(proj1 End)as Ph;unfold heap_ptr_at in Ph,P;rewrite P in Ph;injection Ph as <-.
exists more,rs,zs;split;[exact Step|split;[exact End|split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(writer_preserves_catalog_instance s t hp top parts records zones more rs zs st X CI (Coverage hp st H Named(proj1 CI)) Step (proj1 Span) D Byte Words)]]]]].
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover (fun ix=>Ic hp ix H) Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
End QaB6.

Module QaJ9.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ Qakv QG QfI QdI Qds.
Local Abbreviation remove_body := (function_body guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12 [strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:
forallb(fun k=>forallb(Qah.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member remove_body)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qui Qhz QaLW QaRM QbqI QlN Qnt QlV Qse Qh8 QfI.
Import Qbjd Qu7 QvG Qyq.
Local Example storage_remove_keeps_true_index:
forallb(Qah.entry_ok(builder_index_name true)removal_member)(functions guestAst)=true /\keeps_key(builder_index_name true)removal_member remove_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem indexed_storage_remove_preserves_ownership {F}(initial scan s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (indexed_storage_scan_ownership X u dir packet) in
mapped initial ->reached QG.entry_call initial storage_outer_tail scan ->reached storage_outer_tail scan remove_body s ->
Tables s ->named_storage_index_covered s X ->index_message_separation s msg ->covers_runtime_lookup s bs tx msg owns X ->
(forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b n,instance_segments ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\contained_word b n a) ->
evaluate(remove_body,s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\index_scan_observations s t tx wanted.
Proof.
intros owns Tables M Root At EntryTables Coverage Stable Cover Ic Wc Run.
destruct(remove_entry_caller initial scan s(proj1 M)Root At)as(caller & key & slot & idx & _ & _ & _ & Ad & Sl & Id & _).
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (origin & src & R & Before & AI & _) & _) & _).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Ms.

destruct(xgroup_remove_with_accounts X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After & _).
assert(Words:forall b n a,X b n ->contained_word b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n hp<=w2n heap_limit)by lia.
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof removal_keys as All;apply List.forallb_forall with(x:=k) in All;[|cbn [List.In] in In |- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (remove_body,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_remove_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split;[split|split].
- refine(registered_scan_transports_witness s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _ (fun ix=>Ic hp ix H) Names D Byte Words).
intros parts records zones old fresh ((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI) Dir B T Group Sep.
destruct(private_storage_remove_directory X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id (Names (strlit "bal_accounts") ltac:(cbn;tauto)) Run)as(End & Live & Owner).
exists parts,records,zones;split;[apply directory_growth_refl|split;[exact End|split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(writer_preserves_catalog_instance s t hp hp parts records zones parts records zones st X CI (Coverage hp st H Named(proj1 CI)) (directory_growth_refl _ _ _ _) (N.le_refl _) D Byte Words)]]]]].
- exact(registered_separation_owned_frame s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names (builder_index_name false) ltac:(cbn;tauto)) D Byte Cover (fun ix=>Ic hp ix H) Words).
- exact(scan_descriptor_owned_frame s t bs tx msg fence first owns X (proj1 Ts) Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
End QaJ9.

Module QaKa.
Import QaE1.
Import Qh8.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ Qakv QG QfI QdI Qds.
Import QpS Qb5z Qui QaWF Qhz Qap1 QaES.
Import Qblo Qth QaB6 QaJ9.
Theorem indexed_storage_workspace_add {F}(initial s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X lo:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial (function_body guestFn_add_storage_write) s ->
Tables s ->index_message_separation s msg ->account_scan_workspace s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->has_word s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
owned_query 20 X key ->owned_query 32 X slot ->
(exists outer,gas_cell s tx 32=Word outer /\indexed_row_key s outer key) ->

evaluate((function_body guestFn_add_storage_write),s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\account_scan_workspace t bs tx buf arr msg owns X /\(index_scan_observations s t tx (index_scan_word owns lo bs arr buf) /\transaction_outer_words s t tx /\owns_kept X s t).
Proof.
intros owns Tables M Base At Ts Sep Work Order Ad Sl Id Value Shape Q S Key Run.
pose proof Work as (_ & _ & _ & Index & Cover).
set(all_words:=fun a=>exists b n,X b n /\contained_word b n a).
destruct(indexed_storage_add_preserves_ownership initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X all_words M Base At (proj1 Ts) (proj1(proj2 Ts)) Sep Cover
(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W) Ad Sl Id Value Shape Q S Key Run)as(End & Desc & Words).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof ProofBatch0079.Qui.add_keys as All.
apply List.forallb_forall with(x:=builder_index_name false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey).
pose proof(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct End as(Post & Stable).
destruct QaB6.storage_add_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run)as TrueName.
assert(Keep:owns_kept X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(indexed_storage_writer_frame s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep) Stable)|split].
- eapply(storage_workspace_word_frame s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(transaction_outer_from_workspace s t bs tx msg fence first owns X (proj1(proj1 Ts)) Cover Keep) Keep)].
split;[exact Desc|];intros a W;apply Words;exact(workspace_scan_input s bs tx buf arr msg owns X lo a Work Order W).
Qed.
Theorem indexed_storage_workspace_remove {F}(initial scan s t:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X lo:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
mapped initial ->reached QG.entry_call initial storage_outer_tail scan ->reached storage_outer_tail scan (function_body guestFn_remove_storage_write) s ->
Tables s ->index_message_separation s msg ->account_scan_workspace s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
evaluate((function_body guestFn_remove_storage_write),s)=(Some(panSem.Return ret),t) ->
(Tables t /\index_message_separation t msg) /\account_scan_workspace t bs tx buf arr msg owns X /\(index_scan_observations s t tx (index_scan_word owns lo bs arr buf) /\transaction_outer_words s t tx /\owns_kept X s t).
Proof.
intros owns Tables M Root At Ts Sep Work Order Run.
pose proof Work as (_ & _ & _ & Index & Cover).
set(all_words:=fun a=>exists b n,X b n /\contained_word b n a).
destruct(indexed_storage_remove_preserves_ownership initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X all_words M Root At (proj1 Ts) (proj1(proj2 Ts)) Sep Cover
(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W) Run)as(End & Desc & Words).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root At))as Ms.
pose proof QaWF.removal_keys as All.
apply List.forallb_forall with(x:=builder_index_name false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey).
pose proof(run_keeps_key _ _ Closed (_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct End as(Post & Stable).
destruct QaJ9.storage_remove_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(proj1 Ms) AtTrue _ _ Run)as TrueName.
assert(Keep:owns_kept X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(indexed_storage_writer_frame s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep) Stable)|split].
- eapply(storage_workspace_word_frame s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(transaction_outer_from_workspace s t bs tx msg fence first owns X (proj1(proj1 Ts)) Cover Keep) Keep)].
split;[exact Desc|];intros a W;apply Words;exact(workspace_scan_input s bs tx buf arr msg owns X lo a Work Order W).
Qed.
End QaKa.

Module QaKb.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ Qakv QG QfI QdI Qds.
Import QpS Qb5z Qui QaWF Qhz Qap1 QaES.
Import QalL Qdh QIl.
Lemma indexed_storage_workspace_query {F}(s:state 64 F)bs tx buf arr msg fence first owns X addr outer:
runtime_tables_owning s bs tx msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
gas_cell s tx 32=Word outer ->indexed_row_key s outer addr ->owned_query 20 X addr.
Proof.
intros Runtime (_ & _ & _ & _ & Cover) Slot Key.
pose proof Runtime as(hp & os0 & fs0 & ws0 & H & _).
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & B & T & W & Group & _).
set(spec:=Build_record_table 32 20 24 8).
destruct(row_binding_member s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs & r & ys & Eq & (_ & Field) & Width & _).
change(gas_cell s tx 32=Word(table_address r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(indexed_row_key_owned s hp r addr (proj1(proj1 Group r Member)) Key)as(Fit & Words).
change(table_bytes r=20)in Width;rewrite Width in Fit,Words;split;[exact Fit|].
intros a Q;apply(Cover hp os fs ws H B T W Group a);right;right;right.
destruct(Words a Q)as(b & len & Seg & Cell);exists r,b,len;auto.
Qed.
End QaKb.

Module QaTS.
Import Qwr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qh8 Qh2 QbZ QkN Qdj Qac QeX QdL Qaf QN QT QJ Qaa.

Import Q7J QaER QamJ.
Example checked_storage_scan_scopes:
checked_frame_control storage_inner_marker (listed_builder_call builder_storage_readers) storage_outer_tail=true /\
checked_frame_control(fun _=>false)builder_storage_call builder_storage_scan=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem storage_outer_frame_from_scans {F}(initial s:state 64 F) P:
code initial=guest_table ->reached QG.entry_call initial storage_outer_tail s ->
(forall inner,reached storage_outer_tail s builder_storage_scan inner ->P(state_frame inner) ->
normal_frame builder_storage_scan inner P builder_storage_scan) ->
normal_frame storage_outer_tail s P storage_outer_tail.
Proof.
intros Code Root Inner;pose proof(path_code _ _ Code _ _ Root)as C.
assert(Read:returning_frame_calls storage_outer_tail s P (listed_builder_call builder_storage_readers)).
{ intros f vs cmd ls rt IsCall Lookup on off result At Exec Kept.
unfold listed_builder_call in IsCall;apply existsb_exists in IsCall as(name & Listed & Name).
apply bool_decide_spec in Name;subst name.
change(List.In f [strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:state_frame off=state_frame on);[|now rewrite Frame].
destruct Listed as[<-|[<-|[]]].
- lookup_merge_table_body Lookup (function_body guestFn_htab_item). exact(pure_frame (function_body guestFn_htab_item) eq_refl on off _ (path_code _ _ C _ _ At) Exec).
- lookup_merge_table_body Lookup (function_body guestFn_u256_eq). exact(pure_frame (function_body guestFn_u256_eq) eq_refl on off _ (path_code _ _ C _ _ At) Exec). }
refine(checked_normal_frame_control storage_outer_tail s P C storage_inner_marker (listed_builder_call builder_storage_readers) Read _ storage_outer_tail(proj1 checked_storage_scan_scopes)).
intros p Mark inner t r At Run Normal Pin.
pose proof(initialized_storage_inner_site initial inner p Code(reached_trans _ _ _ _ _ _ Root At)Mark)as Eq;subst p.
exact(Inner inner At Pin inner t r(reached_root _ _)Run Normal Pin).
Qed.
End QaTS.

Module QaVE.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QayZ Qh8 QbZ Qcl QcZ QaV QbY Qax Qan Qac Qbp QU QG QQ QN QT Qaf QJ Qaa.

Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Qaj7 QayZ QaVt Qabr Qa0 Qwr.

Import Q82 QaER QzK QPC.
Local Opaque evaluate guest_table guestAst.
Local Example inner_storage_index_caller_checks:
excludes_site(disallowed_parent storage_index_head no_origin)(fun _=>true)builder_storage_scan=true /\storage_index_head builder_storage_scan=false /\forallb(excluded_entry storage_index_marker builder_children)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma inner_storage_index_caller_address {F}(initial s en:state 64 F)addr:
code initial=guest_table ->reached QG.entry_call initial builder_storage_scan s ->
reached builder_storage_scan s index_body en ->has_word en(strlit "addr")addr ->
eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct storage_index_caller_checked as((Decl & Parents) & _ & _ & Mark & Only & Fn).
destruct inner_storage_index_caller_checks as(Allowed & Off & Closed).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents builder_storage_scan s en index_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "idx_start_storage")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "idx_start_storage")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_storage"=strlit "idx_start_storage" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"))]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(checked_local_at_site storage_index_marker builder_children(strlit "s2")builder_storage_scan s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite <-Same.
Qed.
Local Example inner_add_entry_caller_checks:
excludes_site(disallowed_parent storage_write_entry no_origin)(fun _=>true)builder_storage_scan=true /\storage_write_entry builder_storage_scan=false /\forallb(excluded_entry add_mark builder_children)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma inner_add_entry_caller_address {F}(initial s en:state 64 F)addr:
code initial=guest_table ->reached QG.entry_call initial builder_storage_scan s ->
reached builder_storage_scan s add_body en ->has_word en(strlit "addr")addr ->
eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct add_site_checked as((Decl & Parents) & _ & _ & Mark & Only & Fn).
destruct inner_add_entry_caller_checks as(Allowed & Off & Closed).
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(reached_incoming _ _ _ Decl Parents builder_storage_scan s en add_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "add_storage_write")site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(reached_selected _ _ _ _ _ Code (reached_trans _ _ _ _ _ _ Root Site) IsCall)as Member.
change(List.In site(route_sites(strlit "add_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(path_code _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(checked_local_at_site add_mark builder_children(strlit "s2")builder_storage_scan s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite <-Same.
Qed.
End QaVE.

Module QaTT.
Import Base.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qwr Qh2 Q7J QdL Qac Qaf QN QT QJ Qaa.

Local Lemma normal_frame_decl {F} root (start:state 64 F) P key sh exp body:
normal_frame root start P body ->normal_frame root start P (Dec key sh exp body).
Proof.
intros Body s t r At Run Good Inv;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s exp)as[v|]eqn:V;[|injection Run as <- <-;exact Inv].
destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H|injection Run as <- <-;exact Inv].
destruct(evaluate(body,_))as[o u]eqn:E;injection Run as <- <-.
exact(Body _ _ _ (reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V H)) E Good Inv).
Qed.

Theorem storage_scan_item_frame {F}(inner:state 64 F) P:
code inner=guest_table ->
(forall x,reached builder_storage_scan inner storage_scan_body x ->P(state_frame x) ->
returning_frame_calls storage_scan_body x P (listed_builder_call builder_storage_changes)) ->
normal_frame builder_storage_scan inner P builder_storage_scan.
Proof.
intros Code Writes;rewrite storage_scan_shape at 2.
apply normal_frame_decl,normal_frame_decl,normal_frame_loop.
intros x t r At Run Good Inv;pose proof(path_code _ _ Code _ _ At)as C.
refine(checked_normal_frame_control storage_scan_body x P C (fun _=>false) builder_storage_call
(builder_storage_readers_preserve storage_scan_body x P C(Writes x At Inv)) _
storage_scan_body _ x t r(reached_root _ _)Run Good Inv).
- intros p Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
End QaTT.

Module QdsV.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QayZ QaER Q82 Qabr Qax QcZ QbY Qwr Qh8 QbZ Qcl Qa0 QzK QPC Qbc QJ QN QT Qaf Qaa QG Qac QU QaHY QbzI Qvq Qad Qeh QaX Qar QaD QaJn QaeD QaH Qao2 QjQ QaVt Qaj7 QaII QaJm Q4q Qaww Qdt QdA QcT Qam QY.
Open Scope N_scope.

Import QcBz.


Local Example storage_iteration_checks:
excludes_site(disallowed_parent storage_write_entry no_origin)(fun _=>true)storage_scan_body=true /\
storage_write_entry storage_scan_body=false /\scope_route add_route add_mark storage_scan_body /\
scope_route storage_item_index_route storage_index_marker storage_scan_body /\
excludes_site storage_inner_item_marker builder_children storage_item_seq=true /\
builder_children(strlit "htab_item")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma storage_item_no_reentry {F}(x y:state 64 F):
code x=guest_table ->reached storage_scan_body x storage_scan_body y ->y=x.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_ & <-)|(p & u & Edge & Tail)];[reflexivity|].
destruct storage_iteration_checks as(_ & _ & _ & _ & Seq & Fn).
pose proof(proj1 storage_inner_bindings_checked)as Closed.
assert(E:excludes_site storage_inner_item_marker builder_children p=true).
{ rewrite storage_item_scan_shape in Edge;inversion Edge;subst.
- eapply excluded_body;[exact Closed|exact C|eassumption|exact Fn].
- exact Seq. }
pose proof(excluded_reach _ _ Closed p u storage_scan_body y
(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) E Tail)as Bad;discriminate Bad.
Qed.

Theorem storage_iteration_add_item {F}(initial x en:state 64 F)slot:
code initial=guest_table ->reached QG.entry_call initial storage_scan_body x ->
reached storage_scan_body x add_body en ->has_word en(strlit "slot")slot ->
exists ptr j ls finish v,has_word x(strlit "inner")ptr /\
has_word(set_locals ls(dec_clock x))(strlit "t")ptr /\
has_word(set_locals ls(dec_clock x))(strlit "ordinal")j /\
evaluate(function_body guestFn_htab_item,set_locals ls(dec_clock x))=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord slot;v])),finish).
Proof.
intros Code Root At Arg.
destruct storage_iteration_checks as(Allowed & Off & Route & IndexRoute & _).
destruct(scoped_add_entry_caller storage_scan_body initial x en Allowed Off Code Root At)
as(c & addr & sl & idx & nv & C & Key & Ref & Ad & Sl & _).
unfold has_word in Arg,Sl;rewrite Arg in Sl;injection Sl as <-.
destruct(scoped_add_site_from_index storage_scan_body initial x c Route Code Root C)as(site & I & S2 & E).
assert(K:eval site(RField 1(Var Local(strlit "e")))=Some(ValWord slot))by(cbn[eval]in Ref|-*;rewrite <-E;exact Ref).
destruct(scoped_storage_index_from_item storage_scan_body initial x site IndexRoute Code Root I)
as(y & item_en & finish & k & v & AtItem & (ls & rt & Call & ->) & Item & KeyRead & _).
rewrite K in KeyRead;injection KeyRead as <-.
pose proof(path_code _ _ Code _ _ Root)as Cx.
pose proof(storage_item_no_reentry x y Cx AtItem)as ->.
destruct(storage_item_local_parameters x (strlit "inner")(strlit "j")ls rt Cx Call)as(ptr & j & ArgPtr & T & Ord).
exists ptr,j,ls,finish,v;exact(conj ArgPtr(conj T(conj Ord Item))).
Qed.

Theorem storage_iteration_add_slot {F}(initial x en:state 64 F)hp row slot:
code initial=guest_table ->reached QG.entry_call initial storage_scan_body x ->
reached storage_scan_body x add_body en ->has_word en(strlit "slot")slot ->
has_word x(strlit "inner")(table_address row) ->reusable_instance_ready x hp row ->
indexed_row_key x (table_address row) slot.
Proof.
intros Code Root At Arg Inner Ready.
destruct(storage_iteration_add_item initial x en slot Code Root At Arg)as(ptr & j & ls & finish & v & ArgPtr & T & Ord & Item).
unfold has_word in Inner,ArgPtr;rewrite Inner in ArgPtr;injection ArgPtr as <-.
assert(View:reusable_instance_ready(set_locals ls(dec_clock x))hp row)by exact(ready_same_memory x (set_locals ls(dec_clock x)) hp row Ready eq_refl eq_refl eq_refl).
destruct(reusable_item_returns_indexed_address _ _ hp row j (ValWord slot) v View T Ord Item)as(actual & Eq & Indexed).
injection Eq as <-;exact Indexed.
Qed.
End QdsV.

Module QaKc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QcT QaH QdsV QqS QaER Qsg QzK QPC QIk Qrt QaQ QaJn Qeh QaeD Qad Qvq Qar Qam Qwr Qh8 QG QJ Qaf QN QT QbZ QY Q82 Qaa Qac QU.
Open Scope N_scope.

Theorem directory_iteration_slot_owned {F}(initial scan inner x en:state 64 F)bs tx msg fence first owns hp outer sources X slot:
code initial=guest_table ->reached QG.entry_call initial storage_outer_tail scan ->
reached storage_outer_tail scan builder_storage_scan inner ->reached builder_storage_scan inner storage_scan_body x ->
reached storage_scan_body x add_body en ->has_word en(strlit "slot")slot ->
runtime_tables_owning scan bs tx msg fence first owns ->storage_iterator_directory scan tx hp outer sources ->
storage_outer_snapshot scan inner tx ->
(forall row,List.In row sources ->table_bytes row=32 ->has_word x(strlit "inner")(table_address row) ->reusable_instance_ready x hp row) ->
(forall row,List.In row sources ->table_bytes row=32 ->forall b len a,instance_segments row b len ->contained_word b len a ->exists pp k,X pp k /\ contained_word pp k a) ->
owned_query 32 X slot.
Proof.
intros Code Root Inner Item At Arg Runtime Dir Snapshot Ready Coverage.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as Enter.
pose proof(reached_trans _ _ _ _ _ _ Enter Item)as EnterItem.
destruct(storage_iteration_add_item initial x en slot Code EnterItem At Arg)as(ptr & j & ls & ret & v & Local & _).
destruct storage_inner_bindings_checked as(Closed & _ & _ & _ & Fixed & _ & _ & Mark & _).
pose proof(checked_local_at_site storage_inner_item_marker builder_children(strlit "inner")builder_storage_scan inner Closed (path_code _ _ Code _ _ Enter) Fixed storage_scan_body x Item Mark)as Eq.
assert(AtInner:has_word inner(strlit "inner")ptr)by(unfold has_word;rewrite <-Eq;exact Local).
destruct(selected_iterator_directory_row initial scan inner bs tx msg fence first owns hp outer sources ptr Code Root Inner Runtime Dir Snapshot AtInner)as(row & In & Place & Width).
rewrite <-Place in Local.
pose proof(Ready row In Width Local)as Live.
pose proof(storage_iteration_add_slot initial x en hp row slot Code EnterItem At Arg Local Live)as Indexed.
destruct(indexed_row_key_owned x hp row slot Live Indexed)as(Fit & Words).
rewrite Width in Fit,Words;split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & CW);exact(Coverage row In Width b len a R CW)].
Qed.
End QaKc.

Module Qbn3.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import QaE1.
Import Qsg.
Import QaTS QaP5 QaVE Qai0 Qwr.
Import QaTT QaB6 QaJ9 QaJ8 Qagq Qup.
Theorem returning_storage_tail_at_items {F}(initial scan last baseline:state 64 F) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv (Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\Carry X u) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
(forall X u v,state_frame v=state_frame u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->owns_kept X u v ->Tables X u ->Tables X v ->account_scan_workspace u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(builder_index_name true)=FLOOKUP(globals u)(builder_index_name true) ->Carry X u ->Carry X v) ->
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial storage_outer_tail scan ->Inv scan ->
w2n bs<=w2n arr+128 ->(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
(forall inner x s X key slot,reached storage_outer_tail scan builder_storage_scan inner ->Inv inner ->
reached builder_storage_scan inner storage_scan_body x ->Inv x ->reached storage_scan_body x (function_body guestFn_add_storage_write)s ->
Inv s ->Tables X s ->Carry X s ->account_scan_workspace s bs tx buf arr msg owns X ->
has_word s(strlit "addr")key ->has_word s(strlit "slot")slot ->
owned_query 32 X slot) ->
(forall (vs:list(panSem.v 64)) p ls rt,lookup_code guest_table(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached storage_outer_tail scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,has_word s(strlit "addr")a ->indexed_transaction_address s tx a) ->Inv t) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E (((X & Ts & Work & Extra) & Sep) & Obs & Snap);split;[split|].
- exists X;split;[exact(indexed_storage_loop_frame u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(account_workspace_frame u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(index_separation_same_frame u v msg E Sep).
- exact(conj(scan_observations_trans baseline u v tx wanted Obs(scan_observations_same_frame u v tx wanted E))(storage_outer_snapshot_frame scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,state_frame(state_frame u)=state_frame u)by(intros [];reflexivity).
pose proof AtStart as(((X0 & T0 & _) & _) & _).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached storage_outer_tail scan builder_storage_scan inner ->Inv(state_frame inner) ->
normal_frame builder_storage_scan inner Inv builder_storage_scan).
{ intros inner Inner StartInner.
destruct(Frames (state_frame inner) inner (eq_sym(Id inner))StartInner)as(_ & _ & SInner).
destruct(started_storage_inner_address initial scan inner bs tx msg fence first owns (proj1 M) Root Inner Runtime SInner)as(selected & Field & SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(storage_scan_item_frame inner Inv (path_code _ _ (proj1 M) _ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _ (Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames (state_frame s) s(eq_sym(Id s))Pin)as Live.
unfold listed_builder_call,builder_storage_changes in Allow;cbn[existsb]in Allow.
pose proof Live as(((X & Ts & Work & Extra) & Sep) & Obs & Snap).
pose proof(storage_outer_key_between scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qaj7.storage_index_caller_checked as(_ & _ & _ & _ & _ & Decl).
rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(inner_storage_index_caller_address initial inner s a (proj1 M) InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as <-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qaff.add_decl as(ps & sh & Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(add_entry_caller initial scan s(proj1 M)Root R)as(caller & key & slot & idx & nv & _ & _ & _ & A & K & I & V & Shape & _).
pose proof(Keys inner x s X key slot Inner (Frames _ inner(eq_sym(Id inner))StartInner) Item (Frames _ x(eq_sym(Id x))InvX) InItem Live Ts Extra Work A K)as Qs.
pose proof(inner_add_entry_caller_address initial inner s key (proj1 M) InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as <-.
rename selected into key;destruct CurrentKey as(outer & SlotField & Indexed).
pose proof(indexed_storage_workspace_query s bs tx buf arr msg fence first owns X key outer (proj1(proj1 Ts)) Work SlotField Indexed)as Q.
assert(O:exists outer,gas_cell s tx 32=Word outer /\indexed_row_key s outer key)by(exists outer;auto).
destruct(indexed_storage_workspace_add initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R) Ts Sep Work Order A K I V Shape Q Qs O E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct QaB6.storage_add_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root R)) AtTrue _ _ E)as Name.
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Extra)))|exact Stable]|exact(conj(scan_observations_trans baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(storage_outer_snapshot_step scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps & sh & Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(indexed_storage_workspace_remove initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct QaJ9.storage_remove_keeps_true_index as(Checked & AtTrue).
pose proof(run_keeps_key _ _ Checked (_,s)(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root R)) AtTrue _ _ E)as Name.
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Extra)))|exact Stable]|exact(conj(scan_observations_trans baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(storage_outer_snapshot_step scan s t _ _ tx Snap E Outer))]. }
apply(Frames (state_frame last)last(eq_sym(Id last))).
exact(storage_outer_frame_from_scans initial scan Inv (proj1 M) Root Calls scan last _ (reached_root _ _) Run Logic.I (Frames scan _ (Id scan)AtStart)).
Qed.





Import Qpm Qrt.



Import QaKc QqS.
End Qbn3.

Module QbwY.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.





Import Qpm Qrt Qa4r.
Import QaKc QqS.
End QbwY.

Module Qbn4.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS Qay1 QFL Qu7 QaAJ QaFv QHx Qtp QbE QaRA QaUG.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=
forall hp st,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp st ->forall b len,instance_segments st b len ->X b len.
Import QvG.

 
Import QbgJ QaIT.
Import QaXX.



Import QbE Qtp.
Import Qye QaWB.
Import QaWC.
Import QU8.
Import QaJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qat8 QaIS Qatv QaH Qaw QY Qas Qbn QU QbB Qh8 QjU QbZ Qfe QyC Qaf Qa7 QdL QgO Qaj QZ Q0M QatR Qbh QNN QJ.
Import alignment.
Import QaG9 QrB Qep Q1U QaIR QOr QaFr QaDN Qrx Qd0 Qcc Qap Qai QaY Qej.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import QaHa QaJB.
Import QpS QaJq Qhz Qui.
Import QIz QbI QaH Qar Qam Qad Qfy.
Import Qap1 QZh QaWD QaWE.
Import QvG QaTR QaNw Qu7 QHx Qay1 QFL.
Import QaIT.
End Qbn4.

Module Qcd7.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QbI QPq QdI QZw QnZ.
Import Qael QgZ.

Import QMN Qbi3 Qok Qaz.

 
Theorem registered_transaction_published_set_rows (track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->strong_transaction_target s spec dst ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->rows_at_base s bs arr ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\instance_ready t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\rows_at_base t bs arr.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value R0 Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply registered_runtime_catalog_apart;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(bound_transaction_ready_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M (proj1 Init) Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:instance_ready s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _ (record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,query_words key(table_bytes item)x ->exists b len,other_segments extended peers b len /\contained_word b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C). }
assert(Fit:w2n key+table_bytes item<=dimword 64)by congruence.
destruct(mixed_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t top r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & Wd & Wide & Live).
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;refine(Keep b len a(or_intror(ex_intro _ r(conj _ Seg)))C).
unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact I. }
pose proof(rows_transfer_same_old s t hp top bs arr old Block BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split.
{ exists top,new;split;[exact P|split;[change(table_address item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact(conj Protected RowsT)].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.
End Qcd7.

Module QbSJ.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QdI QnZ QIl Qdh Qjm.

Import QT2 Qbi3 Qok Qaz.

 
Theorem registered_scan_scratch_frame_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(p=buf /\len=64 \/p=block_key_address bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->rows_at_base s bs arr ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\rows_at_base t bs arr.
Proof.
intros M (Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX) Choice Before After Own G Dom Byte Write R0.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_ [-> _]]];lia).
assert(WordFrame:forall b n a,segment_apart b n p len ->contained_word b n a ->memory t a=memory s a).
{ intros b k a Far [L U];apply Write;destruct Far;[left|right];lia. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold segment_apart;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al (conj(N.le_refl _)Max) ltac:(now rewrite G) ltac:(now rewrite G) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:catalog_protected_region parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:catalog_directory t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _) (or_introl eq_refl) ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(catalog_pieces_apart s hp dir parts records zones p len C Cover Rows Zones b k Piece) W). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t hp r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k (conj eq_refl eq_refl) S);[right|left];lia.
- right;pose proof(instance_span s hp index b k Ready S);lia. }
assert(HeatT:catalog_warm_rows t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live (N.le_refl _) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t hp r).
{ intros r I;apply(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
exact(RowWords r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))). }
pose proof(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End QbSJ.

Module Qbfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import lemmas.
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.

Import Qatv QMN Qcd7 QbSJ QLq Qok Qaz.

 
Theorem registered_transaction_set_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,regular b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->rows_at_base s bs arr ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\rows_at_base t bs arr.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V R0 Run.
assert(Q2:forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x).
{ intros a W;destruct(Q a W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C). }
destruct(registered_transaction_published_set_rows true s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns(fun _ _ H=>H)M Init Tin(or_introl Supported)Slot Fit Q2 D K V R0 Run)as(_ & Tt & _ & Rt).
exact(conj Tt Rt).
Qed.

Theorem code_lookup_registered_scan_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
rows_at_base s bs arr ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\rows_at_base t bs arr.
Proof.
intros base owns key M Sk (Before & After) Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->
registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(registered_scan_scratch_frame u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B);intros a _;now rewrite Mem. }
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- split;[exact(Frame s t M Inv (f_equal fst Same)(f_equal snd Same) Dom Byte)|].
exact(same_memory_represented_rows s t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Same))R0).
- destruct(registered_scan_scratch_frame_rows s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B Write R0)as(Iu & Ru).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(registered_scan_tables_frame u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,query_words key(record_key_size spec)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx b len /\contained_word b len a).
{ intros a (j & J & ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address key 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
destruct(registered_transaction_set_rows en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec (table_address q) key (n2w 1) r Me Ie Member ltac:(cbn;tauto) Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia) Query Tab Key Val(represented_rows_frame u en bs _ Entry Ru)Ev)as(Done & Rfin).
pose proof(registered_scan_tables_frame fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End (f_equal fst Final)(f_equal snd Final) Dom Byte)|].
exact(same_memory_represented_rows mid t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Final))(represented_rows_frame fin mid bs _ Exit Rfin)).
Qed.
End Qbfb.

Module QbqJ.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbN Qbd QbU Qbe Qar QaH QaS Qa2 Qa3 Qad Qeh QaX Qam Qcr Qfd Qcs Qe3 Qb4 QT QU QJ QkB QQ QY QaJ Qak Qab Qa5 Qaj Qae.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import QeG.
Import Qev Qcb Qd3 QdE Qe3 QaE.
Import QAe.
Import Qas.
Import Qbd Qa2 Qar Qaz QaH Qei QgC Qam QbI Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import QkB QaH QagV.

 
Theorem set_keeps_below_table {F}(s t:state 64 F)hp r key value ret(x:word 64):
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n x ->w2n x+24<=w2n(table_address r) ->memory t x=memory s x.
Proof.
intros Ready H Hi M T K V Run Lo Below.
pose proof Ready as Ready0.
destruct Ready0 as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & _).
destruct Lay as((Rn & Ro & _) & Rk & _).
apply(reusable_set_segment s t hp r key value ret Ready H Hi M T K V Run x 24 x Lo(N.le_refl _)).
- unfold array_capacity in *;lia.
- unfold table_outside_segment,segment_apart;lia.
- unfold contained_word;lia.
Qed.
End QbqJ.

Module Qblp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import lemmas.
Import QaAI Q0M Qng Qdu QqD QT2 Qax8 Qfy QD1.
Lemma scan_words_same_memory {F}(s t:state 64 F)tx:memory t=memory s ->scan_table_descriptor_words s t tx.
Proof. unfold scan_table_descriptor_words,gas_cell;intros E;rewrite E;auto. Qed.
Lemma scan_words_trans {F}(s u t:state 64 F)tx:
scan_table_descriptor_words s u tx ->scan_table_descriptor_words u t tx ->scan_table_descriptor_words s t tx.
Proof.
intros (A & Fields)(B & Next);split;[exact(eq_trans B A)|intros aw H off I;exact(eq_trans(Next aw(eq_trans A H)off I)(Fields aw H off I))].
Qed.

Import QbqJ Qa74 Qblm QbE.
Import Qjm QaH.

 
Theorem code_lookup_scan_word_x {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
tx40_floor buf tx s ->forall x:word 64,88<=w2n x ->w2n x+24<=w2n buf ->w2n key+52<=w2n x ->memory t x=memory s x.
Proof.
intros base owns key M Sk (Before & After) Early Inv Run Floor x X88 XBuf XKey.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & _)|(u & mid & At & K & G & D & B & Write & Mark & Final & _)].
- pose proof(f_equal fst Same:memory t=memory s)as E;now rewrite E.
- pose proof(registered_scan_scratch_frame s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B Write)as Iu.
pose proof(scan_descriptor_scratch_frame s u bs tx msg fence first owns key 52 (proj1 Inv) Own ltac:(lia) ltac:(lia) Write)as Prefix.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & Hu & _ & Hlim & _ & T72 & _ & _ & _ & _ & Ts & _ & Rows & _ & Grp & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(registered_scan_tables_frame u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Fields:field_table_entry en transaction_code tx (table_address q) key).
{ split;[change(FLOOKUP(globals(state_frame en))(strlit "ts")=Some(ValWord tx));now rewrite Entry|].
split;[change(memaddrs(state_frame en)(tx+n2w 40)%w);rewrite Entry;exact(proj1 Slot)|].
split;[change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot)|auto]. }
destruct(code_set_scan_field_words en fin bs pl rows n bo arr tx log buf msg fence first packet stop r (ex_intro _ tx(ex_intro _ (table_address q)(ex_intro _ key Fields))) Me (proj1 Ie) Ev)as(Head & Keep).
pose proof(f_equal (@memory 64 F) Entry:memory en=memory u)as A.
pose proof(f_equal (@memory 64 F) Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Inq:List.In q((os++fs)++ws))by(rewrite Eq;apply List.in_or_app;left;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity).
assert(Ready:reusable_instance_ready en h q).
{ destruct(proj1(Grp)q Inq)as((LowQ & WidthQ & WideQ & ContentQ) & _).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(reusable_contents_frame u en h h(table_address q)(table_bytes q)(table_stride q)(table_lanes q)(table_arrays_at q)ContentQ(N.le_refl _)WidthQ eq_refl).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cellQ _ _;change(memory(state_frame en)cellQ=memory u cellQ);now rewrite Entry. }
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Hu).
assert(T40:memory s(tx+n2w 40)%w=Word(table_address q)).
{ rewrite<-(Write(tx+n2w 40)%w ltac:(right;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia));exact(proj2 Slot). }
assert(Below:w2n x+24<=w2n(table_address q)).
{ unfold tx40_floor,load_table in Floor;rewrite T40 in Floor;cbn in Floor;lia. }
rewrite E,Z,(set_keeps_below_table en fin h q key(n2w 1)r x Ready He Hlim Me Tab Key Val Ev X88 Below),A.
exact(Write x(or_intror XKey)).
Qed.
End Qblp.

Module QbgZ.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
runtime_tables_owning s bs tx msg fence first owns /\packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s hp parts records zones msg).

Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaz QbX Qb4 Qd1 Qap.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.
Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QdI QgZ Qbi3 Qok Qaz.

 
Theorem transport_growing_packet_catalog_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes (extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> list_zones -> Prop):
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
(forall hp parts records zones old fresh,catalog_directory s hp dir parts records zones ->
withdrawal_scan_regions parts records zones bs tx buf cell ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
reusable_instance_group s hp (plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->catalog_separates_table parts records zones r) ->
extra hp parts records zones ->
exists top more rs zs,w2n hp<=w2n top /\ directory_growth hp parts records zones more rs zs /\
catalog_directory t top dir more rs zs /\
(forall base len a,catalog_protected_region parts records zones base len ->contained_word base len a ->memory t a=memory s a) /\
ending top more rs zs) ->rows_at_base s bs arr ->
packet_catalog_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending /\rows_at_base t bs arr.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads & IX) Dom Byte Global Advance R0.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top & more & rs & zs & Grow & Step & End & Keep & Next).
assert(Below:forall b len,catalog_protected_region parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len ((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir))) q cap Known);lia. }
assert(Protect:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more rs zs b len).
{ intros b len R;exact(catalog_protected_region_after_growth hp _ _ _ _ _ _ _ _ R (Below b len R) Step). }
assert(Move:forall r,instance_ready s hp r ->catalog_separates_table parts records zones r ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a (S b len Seg) Inside). }
pose proof Regions as(Bs & Tx & Cell & Buf & Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t top r).
{ intros r I;exact(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))(Sep r(in_or_app _ _ _(or_introl I)))). }
pose proof(rows_transfer_same_old s t hp top bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom (fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* eapply runtime_group_data_frame;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a (Sep r I b len Seg)).
* split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(catalog_address_floor_after_growth hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.

 
Theorem account_vector_scan_rows {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\
reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)) ->
rows_at_base u bs arr ->
registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\rows_at_base z bs arr.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index R0.
split;[exact(account_vector_scan_tables start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build At Run Low Inv Index)|].
destruct Inv as(Tables & Cat).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
pose (Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>
scan_catalog_key_operand u tx hp old fresh reg parts records zones Rows Group Sep Index).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
refine(proj2(transport_growing_packet_catalog_rows u z bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_protected_region parts records zones packet bytes /\catalog_warm_rows u hp parts records zones msg)
(fun hp parts records zones=>catalog_protected_region parts records zones packet bytes /\catalog_warm_rows z hp parts records zones msg)
Cat Dom Byte(run_keeps_key _ _ vector_index_closed (cmd,u) Code Key _ _ Run)_ R0)).
intros hp parts records zones old fresh Dir Regions T G Sep (Packet & Heat).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))
as(top & more & rs & zs & Grow & Step & End & Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+ exact(proj1(registered_packet_after_growth u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+ exact(catalog_warm_rows_after_growth u z h top dir parts records zones more rs zs msg Dir Step (proj1 Grow) Dom Byte Heat Keep).
Qed.
End QbgZ.

Module QcCZ.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import QaVx QFI Qrx.
Import alignment.
Import Qep Q1U Qa0m QbHY Qbwu Qav.

Import Qa4s Qcdo Qbi3 Qa76 Qok Qaz.

 
Theorem initialized_separated_account_miss_rows input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation s msg ->
rows_at_base s bs arr ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t /\index_message_separation t msg /\
rows_at_base t bs arr /\forall x:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x ->lo<=w2n x ->memory t x=memory s x.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
pose proof(initialized_registered_prior_account input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia))as Ready.
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(index_separation_same_frame m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(initialized_prior_account_rows input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia)(represented_rows_frame s g bs _ En R0)K88 KBo BoArr)as(RowsM & XM).
destruct(registered_account_index_allocation_rows start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D) AR B Low Hi Align Key
(Frame m a After Ready) Sa(represented_rows_frame m a bs _ After RowsM)Alloc)as(TabZ & RowsZ).
destruct(registered_index_allocation_fields start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(declaration_base _ _ _ D)AR B Low Hi Align Key
(Frame m a After Ready)Alloc)as(_ & KeepA).
split;[exact(Frame z t Exit TabZ)|split;[|split;[exact(represented_rows_frame z t bs _ Exit RowsZ)|]]].
- exact(index_separation_same_frame z t msg Exit(account_allocation_separation start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D) AR B Low Hi Align Key (Frame m a After Ready) Sa Alloc)).
- intros x XGap Lo.
assert(X88:88<=w2n x)by(unfold contained_word in XGap;lia).
assert(XBo:w2n x+8<=w2n bo)by(unfold contained_word in XGap;lia).
change(memory(state_frame t)x=memory s x);rewrite Exit;change(memory z x=memory s x).
rewrite(KeepA x X88 ltac:(right;split;[lia|left;lia])).
change(memory(state_frame a)x=memory s x);rewrite After;change(memory m x=memory s x).
rewrite(XM x XGap Lo).
change(memory(state_frame g)x=memory s x);now rewrite En.
Qed.
End QcCZ.

Module Qbg0.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import QaVx QFI Qrx.
Import Qa1W QaKB QaQG QVH Qd0 Qh8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import alignment.
Import Qep Q1U QaO1 Qa4s.
Import QrB Qa8o.

Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import QaAI Q0M Qng Qdu QqD QT2 Qax8 Qfy QD1.
Import QVH Qbd QbU ProtectedGlobal QcD.
Import QaG9 QaKB QbSJ QcCZ Qok Qaz.

 
Theorem index_key_registered_scan_rows {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in
index_key_piece p ->mapped s ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
rows_at_base s bs arr ->evaluate(p,s)=(None,t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
scan_table_descriptor_words s t tx /\(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) /\rows_at_base t bs arr.
Proof.
intros base owns Piece M K Low Hi Inv R0 Run.
destruct(builder_key_piece_frame s t buf p Piece (proj1 M) K ltac:(pose proof(w2n_lt tx);lia) Run)as(_ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Own:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ s t _ (proj1 M) Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(registered_scan_scratch_frame_rows s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns buf 64 M Inv (or_introl(conj eq_refl eq_refl)) Low Hi Own G D Byte Words R0)as(Tb & Rb).
split;[exact Tb|split;[exact(scan_descriptor_scratch_frame s t bs tx msg fence first owns buf 64 (proj1 Inv) Own ltac:(lia) Hi Words)|split;[exact Words|exact Rb]]].
Qed.

 
Theorem initialized_account_index_observations_rows input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x index_body en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->Tables en ->
aligned 3 buf ->index_message_separation en msg ->
rows_at_base en bs arr ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->((Tables t /\index_message_separation t msg) /\index_scan_observations en t tx(index_scan_word owns lo bs arr buf)) /\
rows_at_base t bs arr /\forall x:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x ->lo<=w2n x ->memory t x=memory en x.
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable R0 K88 KBo BoArr ArrBuf Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(wanted:=index_scan_word owns lo bs arr buf).
set(Gap:=fun x:word 64=>contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x).
set(Inv:=fun u=>((Tables u /\index_message_separation u msg) /\index_scan_observations en u tx wanted) /\
rows_at_base u bs arr /\forall x,Gap x ->lo<=w2n x ->memory u x=memory en x).
assert(Transfer:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E(((Tu & Su) & O) & Ru & Xu).
split;[exact(conj(conj(Frame u v E Tu)(index_separation_same_frame u v msg E Su))(scan_observations_trans en u v tx wanted O(scan_observations_same_frame u v tx wanted E)))|].
split;[exact(represented_rows_frame u v bs _ E Ru)|].
intros y G Ly;rewrite<-(Xu y G Ly);exact(f_equal(fun z=>memory z y)E). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
apply(Transfer (state_frame t) t (eq_sym(Id t))).
refine(account_index_from_miss en buf Inv Me _ _ t ret KB (Transfer en _ (Id en)
(conj(conj(conj Init Stable)(scan_observations_same_frame en en tx wanted eq_refl))(conj R0(fun y _ _=>eq_refl)))) Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev))|].
apply(Transfer b _ (Id b));destruct(Transfer (state_frame a) a (eq_sym(Id a)) Ta)as(((Ta' & Sa) & O) & Ra & Xa).
destruct(index_key_registered_scan_rows a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ra Ev)as(Tb & Fd & Words & Rb).
split;[split;[exact(conj Tb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|]|split;[exact Rb|]].
+ apply(scan_observations_trans en a b tx wanted O);split;[exact Fd|intros w (_ & _ & _ & Away & _);exact(Words w Away)].
+ intros y G Ly;rewrite(Words y ltac:(left;unfold Gap,contained_word in G;lia));exact(Xa y G Ly).
- intros a b v Reach Key Ta Ev.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1 Init) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),
<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en (builder_read_bind false)a)in Reach.
pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _ (Id b));destruct(Transfer (state_frame a) a (eq_sym(Id a)) Ta)as(((Ta' & Sa) & O) & Ra & Xa).
destruct(initialized_separated_account_miss_rows input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ra K88 KBo BoArr ArrBuf Ev ltac:(lia))
as(Tb & Sb & Rb & Xb).
split;[split;[exact(conj Tb Sb)|]|split;[exact Rb|]].
+ exact(scan_observations_trans en a b tx wanted O(initialized_account_miss_fields input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
+ intros y G Ly;rewrite(Xb y G Ly);exact(Xa y G Ly).
Qed.
End Qbg0.

Module Qblq.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QaES.
Import Qavv QaGw.
Import QpS Qay1 QFL Qu7 QaAJ QaFv QHx QaRA QaUG.
Import QvG.
Import QbgJ QaIT.
Import QaXX.
Import QbE Qtp.
Import Qye QaWB.
Import QaWC.
Import QU8.
Import QaJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QQe QaQ QQ QG Qaa Qac Qab QN QT Qlf QbG Qaz QKm Qdj Qt2 Qh2 Qa6 Qak.
Import Qat8 QaIS Qatv QaH Qaw QY Qas Qbn QU QbB Qh8 QjU QbZ Qfe QyC Qaf Qa7 QdL QgO Qaj QZ Q0M QatR Qbh QNN QJ.
Import alignment.
Import QaG9 Q1U QaIR QOr QaFr QaDN Qrx QaY Qej.
Import QaHa QaJB.
Import QpS QaJq.
Import QIz QbI QaH Qar Qam Qad Qfy.
Import Qap1 QaWD QaWE.
Import QaTR QaNw Qay1.
Import QaIT.
Import Qbn4 Qok.
Import Qtp.
Import QHx.
Import QFL.
Import Qep.
Import Qai.
Import Qap.
Import Qcc.
Import Qd0.
Import QZh.
Import Qlf.
Import Qak.
Import Qaz.
Import QbG.
Import Qbn.
Import Qh1.

Import QdI Qui Qat9 QaBx.
Import QaX Qu7 Qyq.
Import QvG QKa Qtd QaRA Qhz QaQ QgZ QdK Qbe.
Import Qbfb Qblp QbgZ QatR Qa51 Qbg0 Qa74 QbE.
Import Qb4 Qe3 Qaw Qbd QrB.

 
Theorem ccode_rows_step input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->
storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n(block_key_address bs)+52<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(state_frame caller) ->Inv(state_frame fin) ->
rows_at_base(state_frame caller)bs arr ->rows_at_base((state_frame fin))bs arr /\(forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->lo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory (state_frame fin) y=memory(state_frame caller)y) /\forall off,16<=off /\off+8<=72 ->memory (state_frame fin)(bo+n2w off)%w=memory(state_frame caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan Ord Low BoArr ArrBuf KBo52 caller ls fin rv u At Ev Pre _ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
destruct Pre as(((X & Inc & T & Mk) & Sc) & _ & _).
destruct(indexed_account_scan_frame (state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
pose proof(represented_rows_frame(state_frame caller)u bs _ eq_refl Rc)as Ru.
destruct(code_lookup_registered_scan_rows u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ru Ev)as(_ & Rf).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
split;[exact(represented_rows_frame fin(state_frame fin)bs _ (Id fin) Rf)|split].
2:{ pose proof(proj1 Ord)as Ob.
intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(state_frame caller)(bo+n2w off)%w).
rewrite(code_lookup_scan_word_x u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ReadFloor(bo+n2w off)%w ltac:(lia) ltac:(lia) ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold contained_word in G;destruct Ord as(Ob & _);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold contained_word in G;lia).
change(memory fin y=memory(state_frame caller)y).
rewrite(code_lookup_scan_word_x u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ReadFloor y Y88 YBuf Ky).
reflexivity.
Qed.

Theorem cv_rows_step(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
sourceBase<=w2n msg ->runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
88<=w2n(block_key_address bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(block_key_address bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
rows_at_base u bs arr ->rows_at_base(z)bs arr /\(forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->lo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory z y=memory u y) /\forall off,16<=off /\off+8<=72 ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X & Inc & Rg & Mk) & Su) & Ret & _)_ Ru.
destruct Rg as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
destruct(account_vector_scan_rows start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv
M Base Root Target Look Build(reached_trans _ _ _ _ _ _ Scan At)Run Low Tu Key Ru)as(_ & Rz).
destruct(registered_scan_packet_view u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tu)as(Group & Cat).
destruct(scan_vector_word_frame start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv
M Base Root Target Look Build Scan At Run Group Cat Rx Capture Ret)as(Keep & _).
split;[exact Rz|split].
- intros y G Ly Ky;unfold contained_word in G;exact(Keep y ltac:(lia) ltac:(lia)).
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
exact(Keep(bo+n2w off)%w ltac:(lia) ltac:(lia)).
Qed.

Theorem cidx_rows_step input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->
FLOOKUP(globals x)builder_key=Some(ValWord buf) ->FLOOKUP(globals x)nibble_key=Some(ValWord nib) ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
registered_scan_tables x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
aligned 3 buf ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bo+88<=w2n arr ->lo<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller) in reached account_scan_body x(function_body guestFn_idx_start_account)u ->
evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(state_frame caller) ->Inv(state_frame fin) ->
rows_at_base(state_frame caller)bs arr ->rows_at_base((state_frame fin))bs arr /\(forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->lo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory (state_frame fin) y=memory(state_frame caller)y) /\forall off,16<=off /\off+8<=72 ->memory (state_frame fin)(bo+n2w off)%w=memory(state_frame caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan KB Nib L F I Before Hi U P Capture Init Align K88 KBo BoArr ArrBuf BoArr88 LoBo caller ls fin rv u At Ev Time((_ & Sc) & _)_ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(account_index_entry_frame start x u (proj1 M) Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)builder_key=Some(ValWord buf))by(change(FLOOKUP(globals(state_frame u))builder_key=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame u))nibble_key=Some(ValWord nib));now rewrite Fr).
pose proof(represented_rows_frame(state_frame caller)u bs _ eq_refl Rc)as Ru.
destruct(initialized_account_index_observations_rows input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Init))
(registered_scan_tables_frame x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init) Align(index_separation_same_frame(state_frame caller)u msg eq_refl Sc)Ru K88 KBo BoArr ArrBuf Ev Time)
as((_ & Obs) & Rf & Xf).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
split;[exact(represented_rows_frame fin(state_frame fin)bs _ (Id fin) Rf)|split].
- intros y G Ly Ky;change(memory fin y=memory(state_frame caller)y);rewrite(Xf y G Ly);reflexivity.
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(state_frame caller)(bo+n2w off)%w).
rewrite(proj2 Obs(bo+n2w off)%w);[reflexivity|].
split;[unfold lo in *;lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists bo,72;split;[left;left;left;unfold withdrawal_block_regions,journal_output_regions,request_output_regions;right;right;right;left;left;right;left;split;reflexivity|unfold contained_word;lia].
Qed.
End Qblq.

Module QBq.
Import QpS.
Import QU8.
Import Qap1 QXf Q1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qat8 QaIS Qatv QaH Qaw QY Qas Qbn QU QbB Qh8 QjU QbZ Qfe QyC Qaf Qa7 QdL QgO Qaj QZ Q0M QatR Qbh QNN QJ.
Import alignment.
Import QaG9 QrB Qep Q1U QaIR QOr QaFr QaDN Qrx Qd0 Qcc Qap Qai QaY Qej.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import QaHa QaJB.
Import panLang.
Import QaSK QPC Qcu QfP Qah QKD QrB QNN Qbj QaJ QlX Qdu Qbe Qbw QaS Qa2 QaM.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import QwB QGi.
Import Qui QIz QbI QaH Qar Qam Qad Qfy.

Import QaUR QaVD Qa51 Qtd QvG QpS Q1U QaQ Qhz.

 

Import Qblq Qok Qaz.

 
Definition builder_rows_carry(b:state 64 HostMemory.HostMemory)(bs bo arr tx buf:word 64)(lo:N)(u:state 64 HostMemory.HostMemory):Prop:=
storage_index_protected u bs tx buf arr /\rows_at_base u bs arr /\
(forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->lo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory u y=memory b y) /\
forall off,16<=off /\off+8<=72 ->memory u(bo+n2w off)%w=memory b(bo+n2w off)%w.
End QBq.

Module QbAH.
Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qpm Qrt Qa4r.
Import QaKc QqS.
Import QbwY Qtd Qamk QaVC QaQ Qhz.

 



 
End QbAH.

Module QaP7.
Import QIl Qdh.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6 Qaj.

Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaz QbX Qb4 Qd1 Qap.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import Qaw QY QT QU Qb4 QZ QaE Qfx QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.
Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QdI QnZ QIl Qdh Qjm.
Import Qb5z Qbi3 QT2 Qok Qaz Qh1.
Import QkL.

 
Theorem owns_kept_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->rows_at_base s bs arr ->rows_at_base t bs arr.
Proof.
intros(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & _)(_ & _ & _ & _ & Cover) Dom Byte Keep R0.
pose proof Runtime as(h & oo & ff & ww & Ptr & Al & Max & BsTx & TxF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
assert(Frame:forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Bl Tr Warm Gr a C)as(p & k & A & S);exact(Keep p k a A S). }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.
End QaP7.

Module QbEu.
Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qpm Qrt Qa4r.
Import QaKc QqS.
Import QbwY Qtd Qamk QaVC QaQ Qhz.

 

Import QbAH QBq QaP7 Qok Qaz Qh1.

 
End QbEu.

Module QbSK.
Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qpm Qrt Qa4r.
Import QaKc QqS.
Import QbwY QaQ Qhz.

 

Import QbAH QbEu QBq QaP7 Qok Qaz Qh1.
Import Qamk Qtd QacP Qaa2 QfO QkL QaVC.

 
End QbSK.

Module QaPg.
Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qpm Qrt Qa4r.
Import QaKc QqS.
Import QbwY Qtd Qamk QaVC QaQ Qhz.

 

Import QbAH QBq QaP7 QbEu Qok Qaz Qh1.
Import QIl Qb5z Qye Qdh QpS.

 
Lemma owns_kept_tx72 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
account_scan_workspace s bs tx buf arr msg owns X ->owns_kept X s t ->
forall a,contained_word tx 72 a ->memory t a=memory s a.
Proof.
intros(Runtime & _)(_ & _ & _ & _ & Cover) Keep a C.
pose proof Runtime as(h & oo & ff & ww & Ptr & _).
destruct(runtime_group_snapshot s bs tx msg fence first h owns Runtime Ptr)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
destruct(Cover h os fs ws Ptr Bl Tr Warm Gr a(or_intror(or_introl C)))as(p & k & A & S);exact(Keep p k a A S).
Qed.

 
End QaPg.

Module Qco0.
Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qpm Qrt Qa4r.
Import QaKc QqS.
Import QbwY QaQ Qhz.

 

Import QbAH QbEu QaPg QbSK QBq QaP7 Qok Qaz Qh1.
Import Qamk Qtd QacP Qaa2 QfO QkL QaVC.

 
End Qco0.

Module QdsW.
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
Import Qbln QU8 Qar6 Qaw Qfy QbG Qa3 Qby QdE Qd0 Qas Qh8 Qlf QY QT Qah QaNw QakZ QZh QU Qbn Qap Qak Qep QvG Qapt QQ Qa6 QkC Quk Qcc QFL Qab Qai QcT QJ QbL QbE Qu7 QdI Qhz Qaa QaH Q5y QN QHx QQe Qam Qar QG Qaz QpS Qtp QaJ QbZ QbB Qad Qbe QaS QbV QasT QIz.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qah.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
 

Import SourceSemantics.
 
Theorem scan_vector_message {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X Y:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
indexed_account_scan_state z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
forall (stop:word 64) len0 (sources:word 64->N->Prop) b0,w2n msg+176<=w2n fence+len0 ->
source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources ->
message_warm_order u msg ->message_warm_order z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx stop len0 sources b0 Fit ((Runtime & Cat) & _).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first _ Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & _ & _ & _ & _ & _ & _ & _ & _ & _ & Regions & (_ & Slab) & _).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tl & _ & Gr & ND & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) Operand)
as(top & more & rs & zs & Grow & _ & End & Keep).

apply(message_warm_order_frame u z msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep fence len0 a);[exact Slab|unfold contained_word in *;lia].
Qed.
Theorem scan_code_message input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace u bs tx buf arr msg owns X ->
indexed_account_scan_state fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
message_warm_order u msg ->message_warm_order fin msg.
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong & Span & Apart & ReadFloor & CovIx).
destruct Rf as(StrongF & SpanF & SepF & FloorF & _).
destruct Wu as(Cover & Xb & Xp & Cov & LC).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(proj1 Tu)as(hu & os & fs & ws & H & A & L & BsTx & TxF & FM & MF & FH & Block & Ts & Bl & Tl & _ & Gr & ND & _).
rewrite Block in B;injection B as <-.
destruct(code_lookup_indexed_storage_extension u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord Low (proj1 Cover)(proj2 Cover) Strong Span KeyDir DirBuf ltac:(lia) ReadFloor Ev (fun hp top H T=>read_mark_regions_extend u fin hp top X H T))as(_ & Origin & _ & _).
set(key:=block_key_address bs)in *.
destruct Ord as(KeyLo & KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ fs spec Tl Member)as(xs & q & ys & Eq & Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->reusable_instance_ready u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,instance_segments q p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold segment_apart in *;lia. }
destruct Rq as(Slot & _).
pose proof(w2n_lt fence).
destruct(code_lookup_physical_frame u fin hu tx key q rv Mu H A L Sk ltac:(lia) ltac:(lia) Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top & Pt & _ & Grow & _) & _ & Keep).

apply(message_warm_order_frame u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep msg 176 a);[lia|lia|lia|unfold segment_apart;lia| |exact C].
intros c w Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold segment_apart in *;lia.
Qed.
Theorem scan_index_message input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) prefix Y:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x(function_body guestFn_idx_start_account)u ->
FLOOKUP(globals u)builder_key=Some(ValWord buf) ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered u bs X ->
indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
aligned 3 buf ->index_message_separation u msg ->evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
indexed_account_scan_state fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
message_warm_order u msg ->message_warm_order fin msg.
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
assert(Initial:registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X u dir packet) /\ named_storage_index_span u dir buf /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory u)tx 40 /\storage_index_origin u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(storage_index_origin_frame u u eq_refl))))).
pose proof(proj1 Input)as(hu & os & fs & ws & H & A & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & ND & _).

set(K:=fun(b:word 64)(len:N)=>b=msg /\len=176).
assert(KBd:forall h b len,heap_ptr_at u h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b).
{ intros h b len Hh (-> & ->);assert(h=hu)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in *;change(w2n sponge_frontier)with 2701132496 in *. lia. }
assert(KBf:forall b len,K b len ->segment_apart b len buf 64)by(intros b len (-> & ->);right;lia).
assert(K72:forall h r,heap_ptr_at u h ->reusable_instance_ready u h r ->gas_cell u bs 72=Word(table_address r) ->apart_from K r).
{ intros h r Hh R Gr72.
destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(q & J & ((_ & Slot) & _)).
change(gas_cell u bs 72=Word(table_address q))in Slot.
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;eapply List.nth_error_In;exact J).
assert(r=q)by(apply(reusable_address_unique u h hu r q R(proj1(proj1 Gr q Iq)));congruence);subst r.
intros b len c w (-> & ->) Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold segment_apart in *;lia. }
assert(KAI:forall h r,heap_ptr_at u h ->instance_ready u h r ->FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r).
{ intros h r Hh R N b len c w [(-> & ->)|(-> & ->)] Sc.
- pose proof(proj1(Stable h r Hh N R c w Sc));unfold segment_apart in *;lia.
- destruct(proj2 Input)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & ApartAI & BufAI & _).
assert(r=ai).
{ apply(reusable_address_unique u h hc r ai(fresh_instance_is_reusable u h r R)(fresh_instance_is_reusable u hc ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;exact(BufAI buf 64 c w(conj eq_refl eq_refl)Sc). }
pose proof(account_index_keeps input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
apply(message_warm_order_frame u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;exact(Kept msg 176 a(conj eq_refl eq_refl)C).
Qed.
End QdsW.

Module QcC0.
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
Import Qtp.
Import QHx.
Import QFL.
Import Qep.
Import Qai.
Import Qap.
Import Qcc.
Import Qd0.
Import QZh.
Import Qlf.
Import Qak.
Import Qaz.
Import QbG.
Import Qbn.
Import Qh1.
Import QbE.
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI Qhz Qui Qat9 QaBx.
Import QaX Qu7 Qyq.
Example vector_storage_index_closed:forallb(Qah.entry_ok (builder_index_name true) vector_index_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import QvG QKa Qtd QaRA Qhz QaQ QgZ QdK Qbe.

 

Import SourceSemantics.
Import QaNw QakZ Qfy Qa6 Qap1 QpS Qbh.
Import QU8 QaTR Qbln Qcf QbR Qcv Qax Qf2 QgR QdE QiI.
Import Qa51.


Import Qavg QaE1 Qads.

 
Lemma scan_kept_outer {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s hp r) ->
List.NoDup(map table_address((os++fs)++ws)) ->
w2n tx+72<dimword 64 ->owns_kept(scan_kept s bs tx(os++fs))s t ->
transaction_outer_words s t tx.
Proof.
intros Bl Tl Rd ND Fit Keep.
split;[exact(kept_gas_cell s t _ tx 72 32 Keep (or_intror(or_introl(conj eq_refl eq_refl))) ltac:(lia) Fit)|].
intros h src Live Slot.
destruct(row_binding_member s tx _ fs (Build_record_table 32 20 24 8) Tl ltac:(cbn;tauto))
as(xs & q & ys & Eq & (_ & Stamp) & Width & _).
assert(Q:List.In q fs)by(rewrite Eq;apply List.in_elt).
assert(Qi:List.In q(os++fs))by(apply List.in_or_app;now right).
change(gas_cell s tx 32=Word(table_address q))in Stamp.
assert(src=q)by(apply(reusable_address_unique s h hp src q Live(Rd q Qi));congruence);subst src.
destruct(row_binding_member s bs _ os account_index_table Bl ltac:(apply List.in_or_app;right;now left))
as(us & mark & vs & B & (_ & M) & _).
change(gas_cell s bs 72=Word(table_address mark))in M.
assert(NeB:table_address q<>load_table(memory s)bs 72).
{ change(table_address q<>theWord(gas_cell s bs 72));rewrite M.
rewrite <-List.app_assoc in ND.
intros E;apply(distinct_parts os (fs++ws) mark q ND);[rewrite B;apply List.in_elt|apply List.in_or_app;now left|symmetry;exact E]. }
destruct(row_binding_member s tx _ fs (Build_record_table 40 52 56 8) Tl ltac:(cbn;tauto))
as(us1 & codeRow & vs1 & C & (_ & Code) & W & _).
change(gas_cell s tx 40=Word(table_address codeRow))in Code.
assert(NeT:table_address q<>load_table(memory s)tx 40).
{ change(table_address q<>theWord(gas_cell s tx 40));rewrite Code;intro E.
assert(I:List.In codeRow(os++fs))by(apply List.in_or_app;right;rewrite C;apply List.in_elt).
pose proof(reusable_address_unique s hp hp q codeRow(Rd q Qi)(Rd codeRow I) E)as Same.
change(table_bytes q=20)in Width;change(table_bytes codeRow=52)in W;congruence. }
intros p n a S A;apply(Keep p n a);[right;right;exists q;auto|exact A].
Qed.

Theorem vector_call_protected_tx72_outer {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f (vs:list(panSem.v 64)) cmd ls rt rv X Y:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->
reached builder_incorporation_call b account_scan_body x ->reached account_scan_body x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
indexed_account_scan_state z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
scan_table_descriptor_words x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
storage_index_protected u bs tx buf arr ->(transaction_outer_words u z tx /\(block_outer_empty u bs ->block_outer_empty z bs)) /\storage_index_protected z bs tx buf arr /\(forall a,contained_word tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
destruct Rz as(InputZ & SpanZ & SepZ & FloorZ & _).
destruct(account_vector_storage_index_span start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin & _ & _).
destruct Input as(Runtime & Cat).
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & _ & _ & _ & _ & _ & _ & _ & _ & _ & Regions & _).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tl & _ & Gr & ND & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(scan_catalog_key_operand u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(vector_directory_and_protected_words start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) Operand)
as(top & more & rs & zs & Grow & _ & End & Keep).
assert(Rd:forall r,List.In r(os++fs) ->reusable_instance_ready u hp r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(Eo:old=os).
{ apply(reusable_rows_unique u hp hp bs _ old os B Bl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl I))))|intros r I;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(reusable_rows_unique u hp hp tx _ fresh fs T Tl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror I))))|intros r I;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct Regions as(Bs & Trr & _).
assert(Kept:owns_kept(scan_kept u bs tx(os++fs))u z).
{ intros b0 len a K C;apply(Keep b0 len a);[|exact C].
destruct K as[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]];[exact Bs|exact Trr|exact(Sep r Ir b0 len S)]. }
assert(Grows:forall h',heap_ptr_at z h' ->w2n hp<=w2n h').
{ intros h' P';pose proof(proj1 End)as Pt;unfold heap_ptr_at in Pt,P';rewrite Pt in P';injection P' as <-;exact(proj1 Grow). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[split;[exact(scan_kept_outer u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept)|exact(scan_block_empty u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(storage_index_protected_scan_step u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia) ltac:(lia) Grows Kept Origin SpanZ FloorZ
(registered_fresh72 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ) SepZ P).
Qed.




Theorem get_code_call_protected_tx72_outer input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out(function_body guestFn_get_code)u ->
evaluate(function_body guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
account_scan_workspace u bs tx buf arr msg owns X ->
indexed_account_scan_state fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
storage_index_protected u bs tx buf arr ->(transaction_outer_words u fin tx /\(block_outer_empty u bs ->block_outer_empty fin bs)) /\storage_index_protected fin bs tx buf arr /\(forall a,contained_word tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx P.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong & Span & Apart & ReadFloor & CovIx).
destruct Rf as(StrongF & SpanF & SepF & FloorF & _).
destruct Wu as(Cover & Xb & Xp & Cov & LC).
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(proj1 Tu)as(hu & os & fs & ws & H & A & L & BsTx & TxF & FM & MF & FH & Block & Ts & Bl & Tl & _ & Gr & ND & _).
rewrite Block in B;injection B as <-.
destruct(code_lookup_indexed_storage_extension u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X (read_mark_regions u fin X) Mu Sk Ord Low (proj1 Cover)(proj2 Cover) Strong Span KeyDir DirBuf ltac:(lia) ReadFloor Ev (fun hp top H T=>read_mark_regions_extend u fin hp top X H T))as(_ & Origin & _ & _).
set(key:=block_key_address bs)in *.
destruct Ord as(KeyLo & KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ fs spec Tl Member)as(xs & q & ys & Eq & Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->reusable_instance_ready u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,instance_segments q p size ->segment_apart key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold segment_apart in *;lia. }
destruct Rq as(Slot & _).
pose proof(w2n_lt fence).
destruct(code_lookup_physical_frame u fin hu tx key q rv Mu H A L Sk ltac:(lia) ltac:(lia) Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top & Pt & _ & Grow & _) & _ & Keep).
assert(Q40:table_address q=load_table(memory u)tx 40).
{ destruct Slot as(_ & G40);change(gas_cell u tx 40=Word(table_address q))in G40;change(table_address q=theWord(gas_cell u tx 40));rewrite G40;reflexivity. }
assert(Kept:owns_kept(scan_kept u bs tx(os++fs))u fin).
{ intros b0 len a K C;destruct K as[(-> & ->)|[(-> & ->)|(r & Ir & N72 & N40 & S)]].
- apply(Keep bs 80 a);[lia|lia|lia|unfold segment_apart;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)bs 80 c w BsOwn Sc).
- apply(Keep tx 72 a);[lia|lia|lia|unfold segment_apart;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)tx 72 c w TxOwn Sc).
- assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr & Wr & Wide & Live).
destruct(reusable_table_contents_segments u hu _ _ _ _ Live Lr Wide b0 len S)as(B1 & B2 & B3).
apply(Keep b0 len a B1 B2 B3);[|intros c w Sc|exact C].
+ pose proof(proj2(proj1 Gr r Ir')key 64 b0 len KeyOwn S)as Ap;unfold segment_apart in *;lia.
+ refine(proj2 Gr q r Iq Ir' _ b0 len c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
assert(Grows:forall h',heap_ptr_at fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold heap_ptr_at in Pt,P';rewrite Pt in P';injection P' as <-;lia. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
split;[split;[exact(scan_kept_outer u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept)|exact(scan_block_empty u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(storage_index_protected_scan_step u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia) ltac:(lia) Grows Kept Origin SpanF FloorF
(registered_fresh72 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF) SepF P).
Qed.




Theorem idx_call_protected_tx72_outer input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv (X:word 64->N->Prop) prefix Y:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x(function_body guestFn_idx_start_account)u ->
FLOOKUP(globals u)builder_key=Some(ValWord buf) ->FLOOKUP(globals u)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered u bs X ->
indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
aligned 3 buf ->index_message_separation u msg ->evaluate(function_body guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
indexed_account_scan_state fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
storage_index_protected u bs tx buf arr ->(transaction_outer_words u fin tx /\(block_outer_empty u bs ->block_outer_empty fin bs)) /\storage_index_protected fin bs tx buf arr /\(forall a,contained_word tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
destruct Rf as(InputF & SpanF & SepF & FloorF & _).
assert(Initial:registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X u dir packet) /\ named_storage_index_span u dir buf /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory u)tx 40 /\storage_index_origin u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(storage_index_origin_frame u u eq_refl))))).
destruct(initialized_account_index_indexed_scan input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)
as(Y' & _ & _ & _ & (_ & _ & _ & _ & Origin)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToScan At)))as Cu.
pose proof(proj1 Input)as(hu & os & fs & ws & H & A & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & ND & _).
destruct(proj2 Input)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & ApartAI & BufAI & _).
assert(hc=hu)by(unfold heap_ptr_at in Pc,H;rewrite H in Pc;now injection Pc);subst hc.
assert(Rd:forall r,List.In r(os++fs) ->reusable_instance_ready u hu r)by(intros r Ir;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl Ir))))).
assert(Eo:old=os).
{ apply(reusable_rows_unique u hu hu bs _ old os B Bl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(reusable_rows_unique u hu hu tx _ fresh fs T Tl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct(row_binding_member u bs _ _ account_index_table Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q(os++fs))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(Q72:table_address q=load_table(memory u)bs 72).
{ destruct Slot72 as(_ & G72);change(gas_cell u bs 72=Word(table_address q))in G72;change(table_address q=theWord(gas_cell u bs 72));rewrite G72;reflexivity. }
assert(PreOwn:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity).
assert(BufOwn:owns buf 64)by(left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(InAll:forall r,List.In r(os++fs) ->List.In r((os++fs)++ws))by(intros r Ir;apply List.in_or_app;now left).
assert(Above:forall r b len,List.In r(os++fs) ->instance_segments r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hu /\24<=len).
{ intros r b len Ir S;destruct(Rd r Ir)as(Lr & Wr & Wide' & Live).
destruct(reusable_table_contents_segments u hu _ _ _ _ Live Lr Wide' b len S)as(B1 & B2 & B3).
pose proof(proj2(proj1 Gr r(InAll r Ir))_ _ b len PreOwn S)as Ap;unfold segment_apart in Ap;change(w2n(n2w 88:word 64))with 88 in Ap;lia. }
set(K:=scan_kept u bs tx(os++fs)).
assert(LoB:lo<=w2n bs)by exact L.
assert(KBd:forall h b len,heap_ptr_at u h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b).
{ intros h b len Hh Kb;assert(h=hu)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in LoB;change(w2n sponge_frontier)with 2701132496 in LoB.
destruct Kb as[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]];[lia|lia|destruct(Above r b len Ir S);unfold lo;lia]. }
assert(KBf:forall b len,K b len ->segment_apart b len buf 64).
{ intros b len [(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]];unfold segment_apart;[lia|lia|].
pose proof(proj2(proj1 Gr r(InAll r Ir))buf 64 b len BufOwn S)as Ap;unfold segment_apart in Ap;lia. }
assert(K72:forall h r,heap_ptr_at u h ->reusable_instance_ready u h r ->gas_cell u bs 72=Word(table_address r) ->apart_from K r).
{ intros h r Hh R Gr72;assert(h=hu)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=q).
{ apply(reusable_address_unique u hu hu r q R(Rd q Iq));rewrite Q72;change(table_address r=theWord(gas_cell u bs 72));rewrite Gr72;reflexivity. }
subst r;intros b len c w Kb Sc;destruct(Above q c w Iq Sc)as(Cq & _).
destruct Kb as[(-> & ->)|[(-> & ->)|(r & Ir & N72 & _ & S)]].
- unfold segment_apart;lia.
- exact(proj2(proj1 Gr q(InAll q Iq))tx 72 c w TxOwn Sc).
- refine(proj2 Gr q r(InAll q Iq)(InAll r Ir)_ b len c w S Sc);rewrite Q72;intros E;apply N72;now rewrite E. }
assert(KAI:forall h r,heap_ptr_at u h ->instance_ready u h r ->FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address r)) ->apart_from(with_builder_buffer K buf)r).
{ intros h r Hh R N;assert(h=hu)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=ai).
{ apply(reusable_address_unique u hu hu r ai(fresh_instance_is_reusable u hu r R)(fresh_instance_is_reusable u hu ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;intros b len c w [Kb|Bf] Sc;[|exact(BufAI b len c w Bf Sc)].
destruct Kb as[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]].
- pose proof(ApartAI(n2w 88)(w2n bs+80-88)c w(or_introl(conj eq_refl eq_refl))Sc)as Ap;unfold segment_apart in Ap|-*;change(w2n(n2w 88:word 64))with 88 in Ap;unfold lo in LoB;change(w2n sponge_frontier)with 2701132496 in LoB;lia.
- exact(ApartAI tx 72 c w(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
- exact(ApartAI b len c w(or_intror(or_intror(ex_intro _ r(conj Ir S))))Sc). }
pose proof(account_index_keeps input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(returning_marked_heap_floor(function_body guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top & Pt & GrowT).
assert(Grows:forall h',heap_ptr_at fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold heap_ptr_at in P';rewrite Pt in P';injection P' as <-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
pose proof(w2n_lt fence).
split;[split;[exact(scan_kept_outer u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept)|exact(scan_block_empty u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia) Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(storage_index_protected_scan_step u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia) ltac:(lia) Grows Kept Origin SpanF FloorF
(registered_fresh72 fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF) SepF Prot).
Qed.
End QcC0.

Module QPU.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
runtime_tables_owning s bs tx msg fence first owns /\packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s hp parts records zones msg).

Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaz QbX Qb4 Qd1 Qap.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.
Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QfI Qtj.
Import QdI Qbi3 Qok Qaz.

 
Import QbgZ QgZ Qhz QGA.

 
Theorem account_vector_scan_slab {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f (vs:list(panSem.v 64)) cmd ls rt rv(fence0:word 64)(len0:N):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
(forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\
reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)) ->
registered_scan_with z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0).
Proof.
intros M Base Root Target Look Build At Run Low Inv Index.
pose proof(registered_scan_with_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ Inv)as InvT.
split;[exact(proj1(account_vector_scan_tables start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build At Run Low InvT Index))|].
destruct Inv as(Tables & Cat).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
pose (Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>
scan_catalog_key_operand u tx hp old fresh reg parts records zones Rows Group Sep Index).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
refine(transport_growing_packet_catalog u z bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows u hp parts records zones msg) /\catalog_protected_region parts records zones fence0 len0)
(fun hp parts records zones=>(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows z hp parts records zones msg) /\catalog_protected_region parts records zones fence0 len0)
Cat Dom Byte(run_keeps_key _ _ vector_index_closed (cmd,u) Code Key _ _ Run)_).
intros hp parts records zones old fresh Dir Regions T G Sep ((Packet & Heat) & Slab0).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))
as(top & more & rs & zs & Grow & Step & End & Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split;[split|exact(proj1(registered_packet_after_growth u z h top dir parts records zones more rs zs fence0 len0 Dir Slab0 Step End))]]]]].
+ exact(proj1(registered_packet_after_growth u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+ exact(catalog_warm_rows_after_growth u z h top dir parts records zones more rs zs msg Dir Step (proj1 Grow) Dom Byte Heat Keep).
Qed.
End QPU.

Module QbqK.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
runtime_tables_owning s bs tx msg fence first owns /\packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s hp parts records zones msg).

Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaz QbX Qb4 Qd1 Qap.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.
Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QfI Qtj.
Import QdI Qbi3 Qok Qaz.

 
Import QbgZ QgZ Qhz QGA.

Import QPU QasT QBp Qpm Qh1.

 
Theorem account_vector_source_keep {F}(start en b u z b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f (vs:list(panSem.v 64)) cmd ls rt rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
(forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\
reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)) ->
(forall b1 len,sources b1 len ->w2n fence0<=w2n b1 /\w2n b1+len<=w2n fence0+len0) ->
owns_kept(sources)b0 u ->
owns_kept(sources)b0 z.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index Inside Kb.
destruct Inv as(Tables & Cat).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H2 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & CatBound & Regions & ((Packet & Heat) & Slab0) & IX).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)
(scan_catalog_key_operand u tx h old fresh _ parts records zones T Group Sep Index))
as(top & more & rs & zs & Grow & Step & End & Keep).
intros b1 len a S C;destruct(Inside b1 len S)as(Lo & Hi).
rewrite(Keep b1 len a(protected_inside_region parts records zones fence0 len0 b1 len Slab0 Lo Hi)C);exact(Kb b1 len a S C).
Qed.
End QbqK.

Module QdsX.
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
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum QaQ Qu6 QaS Qa2 Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QaES.
Import Qavv QaGw.
Import QpS Qay1 QFL Qu7 QaAJ QaFv QHx QaRA QaUG.
Import QvG.
Import QbgJ QaIT.
Import QaXX.
Import QbE Qtp.
Import Qye QaWB.
Import QaWC.
Import QU8.
Import QaJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QQe QaQ QQ QG Qaa Qac Qab QN QT Qlf QbG Qaz QKm Qdj Qt2 Qh2 Qa6 Qak.
Import Qat8 QaIS Qatv QaH Qaw QY Qas Qbn QU QbB Qh8 QjU QbZ Qfe QyC Qaf Qa7 QdL QgO Qaj QZ Q0M QatR Qbh QNN QJ.
Import alignment.
Import QaG9 Q1U QaIR QOr QaFr QaDN Qrx QaY Qej.
Import QaHa QaJB.
Import QpS QaJq.
Import QIz QbI QaH Qar Qam Qad Qfy.
Import Qap1 QaWD QaWE.
Import QaTR QaNw Qay1.
Import QaIT.
Import Qbn4 Qok.
Import Qtp.
Import QHx.
Import QFL.
Import Qep.
Import Qai.
Import Qap.
Import Qcc.
Import Qd0.
Import QZh.
Import Qlf.
Import Qak.
Import Qaz.
Import QbG.
Import Qbn.


Import Qui Qat9 QaBx.
Import QaX Qu7 Qyq.
Import QvG QKa Qtd QaRA QaQ QgZ QdK Qbe.
Import Qbfb Qblp QbgZ QatR Qa51 Qbg0 Qa74 QbE.
Import Qb4 Qe3 Qaw Qbd QrB.

 

Import Qblq QPU QbqK Qhz Qds Qpm Qh1.


Import Quk QaKK QNE QbV QJ6 Qapt QasT QdI Qah.
 
Theorem cv_carry_step(start en b x b0:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b account_scan_body x ->
sourceBase<=w2n msg ->runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
88<=w2n(block_key_address bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(block_key_address bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached account_scan_body x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
(forall b1 len,sources b1 len ->w2n fence0<=w2n b1 /\w2n b1+len<=w2n fence0+len0) ->
source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
source_carry b0 z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X & Inc & Rg & Mk) & Su) & Ret & _) (((Y & _ & Rz & _) & _) & _) Inside (SlabU & Ex & Kb & Kai).
destruct Rg as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\ reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)).
{ intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)) Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
set(ext:=fun p k=>owns p k \/ sources p k).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct(account_vector_scan_slab start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first ext f vs cmd ls rt rv fence0 len0
M Base Root Target Look Build Here Run Low (conj Ex(proj2 SlabU)) Key)as(Next & CatZ).
refine(conj (conj (proj1 (proj1 Rz)) CatZ) (conj Next (conj _ _))).
- exact(account_vector_source_keep start en b u z b0 bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv fence0 len0 sources
M Base Root Target Look Build Here Run Low SlabU Key Inside Kb).
- destruct SlabU as(Rt & Cat).
pose proof Rt as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H2 & Dir & B & T & Group & StrongU & Sep & Name & Width & Start & Ready & Away & Scratch & Safe & Floor & CatBound & Regions & ((Packet & Heat) & Slab0) & IX).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)
(scan_catalog_key_operand u tx h old fresh _ parts records zones T Group Sep Key))
as(top & more & rs & zs & Grow & Step & End & Keep).
assert(Closed:keeps_key (builder_index_name false)vector_index_family cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Build Here)))as Code.
intros hz q Hz ReadyQ Nq.
pose proof(eq_trans (run_keeps_key _ _ vector_index_closed (cmd,u) Code Closed _ _ Run) Name)as Nz.
rewrite Nz in Nq;injection Nq as AddrEq.
assert(E:q=index).
{ refine(unchanged_row_header_identity u z h hz index q (fresh_instance_is_reusable u h index Ready)
(fresh_instance_is_reusable z hz q ReadyQ) ltac:(congruence) _).
intros a W;exact(Keep (table_address index) 88 a (Safe _ _ (or_introl(conj eq_refl eq_refl))) W). }
subst q;exact(Kai h index H Ready Name).
Qed.
End QdsX.

Module QcC1.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QdI QnZ QIl Qdh Qjm.

Import QT2 Qbi3 Qok Qaz.

 
Import QbSJ Qhz.

 
Import QaKK QUA.
Theorem registered_scan_scratch_frame_slab_origin {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len(fence0:word 64)(len0:N):
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
(p=buf /\len=64 \/p=block_key_address bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->rows_at_base s bs arr ->
builder_index_origin s t /\
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\rows_at_base t bs arr.
Proof.
intros M (Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & SlabE) & IX) Choice Before After Own G Dom Byte Write R0.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_ [-> _]]];lia).
assert(WordFrame:forall b n a,segment_apart b n p len ->contained_word b n a ->memory t a=memory s a).
{ intros b k a Far [L U];apply Write;destruct Far;[left|right];lia. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold segment_apart;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al (conj(N.le_refl _)Max) ltac:(now rewrite G) ltac:(now rewrite G) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:catalog_protected_region parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:catalog_directory t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _) (or_introl eq_refl) ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(catalog_pieces_apart s hp dir parts records zones p len C Cover Rows Zones b k Piece) W). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t hp r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k (conj eq_refl eq_refl) S);[right|left];lia.
- right;pose proof(instance_span s hp index b k Ready S);lia. }
assert(HeatT:catalog_warm_rows t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live (N.le_refl _) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t hp r).
{ intros r I;apply(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
exact(RowWords r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))). }
pose proof(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[exact(same_index_origin s t hp hp index H Ready Name Stop Ix ltac:(now rewrite G))|].
split;[|exact RowsT].
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj(conj Packet HeatT)SlabE).
Qed.
End QcC1.

Module QcC2.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QbI QPq QdI QZw QnZ.
Import Qael QgZ.

Import QMN Qbi3 Qok Qaz.

 
Import Qcd7 Qhz.

 
Import QaKK QUA.
Theorem registered_transaction_published_set_slab_origin {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret (owns:word 64->N->Prop)(fence0:word 64)(len0:N):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
List.In spec tx_rows ->strong_transaction_target s spec dst ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,owns b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->rows_at_base s bs arr ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
builder_index_origin s t /\
(exists hp row,heap_ptr_at t hp /\table_address row=dst /\instance_ready t hp row) /\
registered_scan_with t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\rows_at_base t bs arr.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value R0 Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(registered_scan_packet_view s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (registered_scan_with_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(bound_transaction_ready_set s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M (proj1 Init) Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/instance_segments index b len).
assert(WithIndex:reusable_instance_group s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes [O|Ix] Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I))) b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold segment_apart in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(table_contents_segments _ _ _ _ _ _ Live L Wide b len Part). }
destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:instance_ready s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _ (record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->table_address item<>table_address q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2 (map table_address front)(map table_address post)(table_address item) Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,query_words key(table_bytes item)x ->exists b len,other_segments extended peers b len /\contained_word b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R)) C). }
assert(Fit:w2n key+table_bytes item<=dimword 64)by congruence.
destruct(mixed_insert_preserves_directory s t hp extended item peers key value directory parts records zones ret M ltac:(congruence) Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(reusable_rows_by_membership s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=external_regions parts hp top)in *.
set(new:=replace_arrays item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _) I)).
pose proof(reusable_rows_by_membership t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:instance_ready t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t top r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & Wd & Wide & Live).
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;refine(Keep b len a(or_intror(ex_intro _ r(conj _ Seg)))C).
unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact I. }
pose proof(rows_transfer_same_old s t hp top bs arr old Block BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[exact(same_index_origin s t hp top index H IndexReady IndexName P Ix ltac:(rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName))|].
split.
{ exists top,new;split;[exact P|split;[change(table_address item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact(conj Protected RowsT)].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(updated_row_bindings t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i [8;24;40;56] /\gas_cell s tx i=Word(table_address r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold gas_cell in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold contained_word;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Live (proj1 Span) Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(block_set_names s t ret M Run (builder_index_name false) ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes [Prefix|[TxPart|(r & I & R)]] Part.
** exact(IndexApart b len p bytes (or_introl Prefix)Part).
** exact(IndexApart b len p bytes (or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold segment_apart in *;tauto.
++ split;[exact IndexBuf|split;[exact(catalog_relocated_table s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,catalog_protected_region parts records zones b len ->catalog_protected_region more records zones b len).
{ intros b len ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:catalog_protected_region parts records zones packet(w2n stop-w2n packet) ->
catalog_protected_region more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet & Heat) & SlabE);split;[split;[now apply MovePacket|]|].
2:{ destruct SlabE as((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
apply(catalog_warm_rows_after_peer_set s t hp top directory parts records zones more records zones msg Dir Growth (proj1 Span) Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold contained_word in *;lia].
Qed.
End QcC2.

Module QcWN.
Import Base.
Import words.
Import panSem.
Import QaH QaD Qad Qeh Qjm Qar Qam Qh1 QY Qhw Qrt Qac QN QT QJ.
Open Scope N_scope.

Import Qpm Qh1 Qam.

 
Lemma scratch_source_keep {F}(s t b0:state 64 F)(sources:word 64->N->Prop)(p:word 64)(len:N):
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
(forall b n,sources b n ->w2n p+len<=w2n b) ->
owns_kept(sources)b0 s ->owns_kept(sources)b0 t.
Proof.
intros W Above Kb b n a S(Lo & Hi);pose proof(Above b n S)as Ab.
rewrite(W a ltac:(right;lia));exact(Kb b n a S(conj Lo Hi)).
Qed.
End QcWN.

Module QbSL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import lemmas.
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.

Import Qatv QMN Qcd7 QbSJ QLq Qok Qaz.

 
Import Qbfb QcC1 QbXW QcC2 Qhz Qds.


Import Quk QaKK QcWN Qpm Qh1 QaQ.

Lemma runtime_base {F}(s:state 64 F)bs tx msg fence first (owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/ X b n) ->
runtime_tables_owning s bs tx msg fence first owns.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P;exact(Ap b k c l(or_introl O)P)].
Qed.

Lemma scratch_carry {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p len fence0 len0 (sources:word 64->N->Prop)(b0:state 64 F):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Carry:=fun u=>source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
mapped s ->Carry s ->
(p=buf /\len=64 \/p=block_key_address bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->rows_at_base s bs arr ->
(forall b k,sources b k ->w2n p+len<=w2n b) ->
Carry t /\rows_at_base t bs arr.
Proof.
intros owns Carry M (Sl & Ex & Kb & Kai) Choice Before After Own G Dom Byte Write Rows Above.
set(ext:=fun b k=>owns b k \/sources b k).
destruct(registered_scan_scratch_frame_slab_origin s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first ext p len fence0 len0
M (conj Ex(proj2 Sl)) Choice Before After (or_introl Own) G Dom Byte Write Rows)as(O & (Et & Cat) & Rt).
refine(conj (conj (conj (runtime_base t bs tx msg fence first owns _ Et) Cat) (conj Et(conj _ (kai_origin _ _ _ _ O Kai)))) Rt).
refine(scratch_source_keep s t b0 sources p len Write Above Kb).
Qed.

Theorem transaction_carry {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Carry:=fun u=>source_carry b0 u bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence first fence0 len0 sources in
mapped s ->Carry s ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,query_words key(record_key_size spec)x ->exists b len,regular b len /\contained_word b len x) ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->rows_at_base s bs arr ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Carry t /\rows_at_base t bs arr.
Proof.
intros regular owns Carry M (Sl & Ex & Kb & Kai) Tin Supported Slot Fit Q D K V R0 Run.
set(ext:=fun b k=>owns b k \/sources b k).
assert(Q2:forall x,query_words key(record_key_size spec)x ->exists b len,ext b len /\contained_word b len x).
{ intros a W;destruct(Q a W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl(or_introl R))) C). }
destruct(registered_transaction_published_set_slab_origin s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret ext fence0 len0
(fun _ _ H=>or_introl H) M (conj Ex(proj2 Sl)) Tin(or_introl Supported)Slot Fit Q2 D K V R0 Run)as(O & _ & (Et & Cat) & Words & Rt).
refine(conj (conj (conj (runtime_base t bs tx msg fence first owns _ Et) Cat) (conj Et(conj _ (kai_origin _ _ _ _ O Kai)))) Rt).
intros b l a S W;rewrite(Words b l a (or_intror S) W);exact(Kb b l a S W).
Qed.
End QbSL.

Module QdsY.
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
Import QuJ QeS Qar Qbj QaX Qam QaD Qad QZ QbU Qbd QaS Qa2 Qb8 Qbe QaJ Qa3 Qrj QbN QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah QcO Qnm.
Open Scope N_scope.
Import QRb QgF QiJ QfI QOG Qd9 Qcw QiI Qby QbV Qxw.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import QZv QqW QaQ QaH Qaw Qu6 QRu QbL QbV Qbn QA7 Qil QkL Qds QdK.
Import Qvq QIA QY0.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import QdI QZw QnZ QaBw.
Import Qaje QNN Qj3 QoA Qvq Qh2 Qac QaJ QU.
Import QaFu Qhy Qb7.
Import SourceSemantics Parameters.
Import Qacz QaNo QKD QcJ QbG Qcc Qap Qak Qai QaY.
Import QaVx QFI Qrx.
Import Qa1W QaKB QaQG QVH Qd0 Qh8.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import alignment.
Import Qep Q1U QaO1 Qa4s.
Import QrB Qa8o.
Import QaJ QaS QayB Qbfa QbU Qbd Qas QZ.
Import QU8 Qa91 Qui Qhz.
Import Qavv Qa4d Qye.
Import Qay1 QFL Qu7 QaAJ QaFv QHx Qtp QbE Qbc4 Qa92 QbgY.
Import QaG9 QaKB QbSJ QcCZ.


Import ProtectedGlobal Quk QbSL Qpm Qok Qaz Qbg0.

Theorem index_carry input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret (X:word 64->N->Prop) prefix fence0 len0 sources (b0:state 64 HostMemory.HostMemory):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership Y u dir packet) /\ named_storage_index_span u dir buf /\scan_index_separation u bs /\load_table(memory u)tx 40=load_table(memory en)tx 40 /\storage_index_origin en u in
let Carry:=fun u=>source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x index_body en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->account_index_tables_covered en bs X ->Reg en X ->
aligned 3 buf ->index_message_separation en msg ->
rows_at_base en bs arr ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry en ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> Carry t.
Proof.
intros owns Reg Carry D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable R0 K88 KBo BoArr ArrBuf Above Cen Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(covers_runtime_lookup en bs tx msg owns X ->covers_runtime_lookup a bs tx msg owns X) /\account_index_tables_covered a bs X /\index_message_separation a msg).
assert(RegFrame:forall u v Y,state_frame v=state_frame u ->Reg u Y ->Reg v Y).
{ intros u v Y E (T & Span & S & W & OrU);split;[exact(indexed_storage_ownership_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(named_storage_span_frame u v dir buf E Span)(conj(scan_index_separation_frame u v bs E S)(conj (eq_trans (f_equal(fun z=>load_table(memory z)tx 40) E) W)(storage_index_origin_trans en u v OrU(storage_index_origin_frame u v E))))). }
assert(Fr:forall a b,state_frame b=state_frame a ->Pre a ->Pre b).
{ intros a b E (T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj (fun Ce=>lookup_coverage_same_frame a b bs tx msg owns X E(Cx Ce))(conj(account_index_covered_frame a b bs X E Mk)(index_separation_same_frame a b msg E A)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(Move:forall a b,state_frame b=state_frame a ->Carry a ->Carry b).
{ intros a b E;exact(source_carry_frame a b b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources E). }
set(Full:=fun u=>Pre u /\rows_at_base u bs arr /\Carry u).
assert(Transfer:forall a b,state_frame b=state_frame a ->Full a ->Full b).
{ intros a b E (T & R & C);exact(conj(Fr a b E T)(conj(represented_rows_frame a b bs _ E R)(Move a b E C))). }
apply(Move(state_frame t)t(eq_sym(Id t))).
refine(builder_index_miss_post false en buf Full Carry _ Me _ _ t ret KB
(Transfer en _ (Id en)(conj (conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))) (conj R0 Cen))) Run).
- intros a (_ & _ & Ca);exact Ca.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev)as(Loc & Words).
split;[exact Loc|apply(Transfer b _ (Id b))].
destruct(Transfer (state_frame a)a (eq_sym(Id a))Ta)as(((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa) & RowsA & CarryA).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Own:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro g;refine(ProtectedGlobal.globals_check_sound g _ (routine_keeps_global_sound g 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(scratch_carry a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first buf 64 fence0 len0 sources b0 Ma CarryA
(or_introl(conj eq_refl eq_refl)) Low Hi Own G Dom Byte Words RowsA Above)as(CarryB & RowsB).
split;[|exact(conj RowsB CarryB)].
destruct(account_index_key_indexed_scan a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(account_key_keeps_index_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:scan_index_separation b bs).
{ apply(scan_index_separation_from_coverage a b bs Origin);[|exact(block_pointer_from_runtime b bs tx msg fence first owns (proj1 Ib))|exact SepA].
intros h r P0 Rq S0 W CW;exact(Adv W CW h r P0 Rq S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(storage_index_origin_trans en a b OrA Origin)))))).
refine(conj Rb(conj _ (conj Cb(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Sa Ev)))).
intro Ce;exact(account_index_key_lookup_coverage a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi (registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1(proj1 Initial)) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib))by(rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en (builder_read_bind false)a)in Reach;pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Move b _ (Id b));destruct(Transfer (state_frame a)a (eq_sym(Id a))Ta)as(((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa) & RowsA & CarryA).
exact(miss_carry input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix fence0 len0 sources b0 D Root OA Na L F I U P
(registered_scan_with_tables a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra) Arg Slot Row Key Low Hi Align Sa RowsA K88 KBo BoArr ArrBuf Xp Wide
(fun h r H R S=>Ca h r H R(or_introl S)) Ra SpanA SepA Above CarryA Ev ltac:(lia)).
Qed.
End QdsY.

Module Qblr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import QaD Q12 Qas Qaw QaH Qbh Qaks Qcs Qfd Qarg QkB Qam Qar QaS Qa2 Qbj QbL Qad QY QaX QZ QaJ QU Qbn Qi4 Qbe Qbw QaG.
Import lemmas.
Import QaAI Q0M Qng QqD QT2 QD1.
Import QMN Qax8 Qfy Qbd QbU QbI QbN Qas QZ Qdu.
Import alignment.

Import Qatv QMN Qcd7 QbSJ QLq Qok Qaz.

 
Import Qbfb QcC1 QbXW QcC2 Qhz Qds.


Import Quk QbSL Qpm.
Theorem code_lookup_carry {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in let key:=block_key_address bs in
let Carry:=fun u=>source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
(forall b k,sources b k ->w2n key+52<=w2n b) ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
Carry s ->rows_at_base s bs arr ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
Carry t /\rows_at_base t bs arr.
Proof.
intros base owns key Carry Above M Sk (Before & After) Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->Carry u ->
rows_at_base u bs arr ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u -> Carry v).
{ intros u v Mu T Ru Mem G D B;refine(proj1(scratch_carry u v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key 52 fence0 len0 sources b0 Mu T
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B _ Ru Above));intros a _;now rewrite Mem. }
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- split;[exact(Frame s t M Inv R0(f_equal fst Same)(f_equal snd Same) Dom Byte)|].
exact(same_memory_represented_rows s t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Same))R0).
- destruct(scratch_carry s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key 52 fence0 len0 sources b0 M Inv
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B Write R0 Above)as(Iu & Ru).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(returning_mark_read u mid 40 "k" tx (table_address q) key (proj1 Mu) Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(source_carry_frame u en b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mu).
assert(Bound:gas_cell en tx(record_offset spec)=Word(table_address q)).
{ change(gas_cell(state_frame en)tx 40=Word(table_address q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,query_words key(record_key_size spec)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx b len /\contained_word b len a).
{ intros a (j & J & ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address key 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
destruct(transaction_carry en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec (table_address q) key (n2w 1) r fence0 len0 sources b0 Me Ie Member ltac:(cbn;tauto) Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia) Query Tab Key Val(represented_rows_frame u en bs _ Entry Ru)Ev)as(Done & Rfin).
pose proof(source_carry_frame fin mid b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(represented_rows_frame fin mid bs _ Exit Rfin)(f_equal fst Final)(f_equal snd Final) Dom Byte)|].
exact(same_memory_represented_rows mid t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Final))(represented_rows_frame fin mid bs _ Exit Rfin)).
Qed.
End Qblr.

Module Qbdn.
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
Import Qa3 Qds QnZ QY Qh6 QU QZ QgZ Qgn QQ Qa2 QcT QJ QbL QdI QaH QaQ QN Qam Qar QG QaJ QbZ QbB Qad Qbe Qd4 QasT QIz QPU.
Open Scope N_scope.
Import list.
Import Qye Qh1 Qdh.
Lemma covered_index_frame {F}(s t:state 64 F)bs hp top os rest owns (cover:word 64->N->Prop):
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
reusable_instance_group s hp owns(os++rest) ->
cover bs 80 ->(forall r,List.In r os ->forall b len,instance_segments r b len ->cover b len) ->
(forall b len x,cover b len ->contained_word b len x ->memory t x=memory s x) ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros H Top Grow Limit Dom Byte Block Group Base Rows Keep R.
destruct R as(h & item & P0 & (D & Cell) & R & W).
unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-.
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ _ Block In)as(pre & q & post & ListEq & Sq & _).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q(os++rest))by(apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready & Apart).
assert(E:item=q).
{ apply(reusable_address_unique s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[account_index_table record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact Top|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold gas_cell in *;rewrite(Keep bs 80 _ Base);[exact Cell|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- apply(widen_truncate_row t hp top q Grow);apply(truncate_row_segments s t hp q R Dom Byte).
intros b len x Seg;exact(Keep b len x(Rows q Member b len Seg)).
Qed.

Theorem account_vector_index {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f (vs:list(panSem.v 64)) cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start system_incorporate_call en ->
List.In(f,cmd)account_vector_targets ->lookup_code guest_table f vs=Some(cmd,(ls,rt)) ->
reached system_incorporate_call en builder_incorporation_call b ->reached builder_incorporation_call b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall key,has_word u(strlit "addr")key ->exists r h,owned_query 20 (instance_segments r) key /\
reusable_instance_ready u h r /\gas_cell u tx 16=Word(table_address r)) ->
linked_block_index u bs ->linked_block_index z bs.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index.
destruct Inv as(Tables & Cat).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H2 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & CatBound & Regions & (Packet & Heat) & IX).
pose proof(proj1 Dir)as Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(vector_directory_and_protected_words start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)
(scan_catalog_key_operand u tx h old fresh _ parts records zones T Group Sep Index))
as(top & more & rs & zs & Grow & Step & End & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(covered_index_frame u z bs h top old fresh _ (catalog_protected_region parts records zones)
H (proj1 End) (proj1 Grow) ltac:(lia) Dom Byte B Group (proj1 Regions) _ Keep).
intros r I;apply Sep;apply in_or_app;auto.
Qed.
End Qbdn.

Module Qbls.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qfy Qas Q0M QY QT Qbn Qgn QQ Qa6 Qab Qag QT2 QdI QaQ Qam Qaz QaJ Qad QNv Qd4 Qbdn.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import lemmas.
Import alignment.

 

Lemma same_block_index {F}(s t:state 64 F)bs:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros Same Dom Byte (hp & r & H & (D & Cell) & R & W).
assert(M:memory t=memory s)by exact(f_equal fst Same).
assert(G:globals t=globals s)by exact(f_equal snd Same).
exists hp,r;split;[unfold heap_ptr_at;now rewrite G|].
split;[split;[now rewrite Dom|unfold gas_cell;now rewrite M]|].
split;[apply(truncate_row_segments s t hp r R Dom Byte);intros;now rewrite M|exact W].
Qed.

Theorem code_lookup_index {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
let owns:=add_interval base packet stop in let key:=block_key_address bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
storage_key_order bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
linked_block_index s bs ->evaluate(body,s)=(Some(panSem.Return rv),t) ->linked_block_index t bs.
Proof.
intros base owns key M Sk (Before & After) Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(get_code_storage_key_transition s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia) Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- exact(same_block_index s t bs Same Dom Byte R0).
- pose proof(registered_scan_scratch_frame s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early))) Before ltac:(lia) Own G D B Write)as Iu.
apply(same_block_index mid t bs Final Dom Byte).
refine(transaction_read_keeps_block_index u mid bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
(Build_record_table 40 52 56 8) "k" key
(runtime_tables_with_packet u _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Iu)) _ ltac:(cbn;tauto) (path_mapped _ _ _ _ M At) K Mark).
destruct(proj1 Inv)as(h & os & fs & ws & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
refine(covered_index_frame s u bs h h os (fs++ws) owns (fun c len=>w2n c+len<=w2n key \/w2n key+64<=w2n c)
H _ (N.le_refl _) ltac:(lia) D B Block _ (or_introl Before) _ _ R0).
+ unfold heap_ptr_at;now rewrite G.
+ now rewrite app_assoc.
+ intros r Ir c len Seg;apply or_comm;exact(proj2(proj1 Gr r ltac:(apply in_or_app;left;apply in_or_app;auto))key 64 c len Own Seg).
+ intros c len y Sep C;unfold contained_word in C;apply Write;lia.
Qed.
End Qbls.

Module QdsZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaw Qa3 QIA Qas QY QT QU Qj3 Qbn QZ Qgn Qvq QbzF QQ Qac QbL QNN QdI QaH QaQ Qam Qar QeS QaJ Qad Qbe QaS.
Open Scope N_scope.
Import alignment.

Local Abbreviation setter := (function_body guestFn_htab_set).

Lemma block_query_index {F}(s t:state 64 F)bs tx msg fence first dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
gas_cell s bs 72=Word dst ->block_set_query s tx account_index_table owns key ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros BsO M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
D Operand ArgD Key Val Run (h & q & H & (DomQ & Slot) & Rq & Width).
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s bs _ _ account_index_table Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
change(gas_cell s bs 72=Word(table_address target))in Dptr;rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (proj1 Rq)Rt);congruence);subst q.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\reusable_instance_ready s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(block_query_at_row s hp tx account_index_table owns key owns (pre++tail) target fresh Operand Dw (fun _ _ H=>H) Tx FreshPeer)as(Fit & Q).
destruct(linked_ordered_insertion s t hp owns pre target tail key value ret M ltac:(congruence) Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
exists top,(replace_arrays target arrays);split;[exact P|split;[split|exact(conj Ready Width)]].
- now rewrite Dom.
- unfold gas_cell in *;rewrite(W bs 80 _ BsO);[exact Slot|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem registered_account_mark_index {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
linked_block_index s bs ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
linked_block_index t bs.
Proof.
intros owns M Inv Addr Aw Indexed Index Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
apply(block_index_frame fin t bs Exit).
refine(block_query_index en fin bs tx msg fence first _ addr (n2w 1) rv owns _ Me (proj1 Ie) D _ T K V Body (block_index_frame s en bs Entry Index)).
- left;left;left;left;auto.
- right;exists spec,aw;auto.
Qed.
End QdsZ.

Module Qds0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw Qb7 QbG QdsZ Qas QY QT QU Qav Qbn Qap Qak Qgn Qvq QQ Qcc QKD Qab Qai Qbd Qhy Qaf QJ QaY Qac QaFu QNN QdI Qcf Qaa Qbh QN Qam Qar QG Qbdn Qe4 Qfk.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.

Theorem account_witness_index input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
linked_block_index en bs ->linked_block_index last bs.
Proof.
intros owns D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(SegLo:forall m,List.In m((os++fs)++ws) ->forall c kl,instance_segments m c kl ->w2n bs+80<=w2n c /\w2n c+kl<=w2n hp).
{ intros m Im c kl Seg.
destruct(proj1 Gr m Im)as((V & Wd & Wide & Live) & Apart).
destruct(reusable_table_contents_segments en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb & Min & End).
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold segment_apart in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
refine(covered_index_frame en last bs hp next os (fs++ws) owns
(fun p len=>lo<=w2n p /\w2n p+len<=w2n hp) Hp H (proj1 Span) ltac:(lia) Dom Byte Br _ _ _ _).
- now rewrite app_assoc.
- split;lia.
- intros r I0 b len Seg.
destruct(SegLo r ltac:(apply in_or_app;left;apply in_or_app;left;exact I0)b len Seg);split;lia.
- intros b len x [Lb Hb] [Lx Hx];apply Old;lia.
Qed.
Theorem initialized_prior_account_index input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros owns D start Root At Nib lo L U P Init Arg Slot Row Run Cut R0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(block_index_frame s t bs Eq R0).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
pose proof(registered_account_mark_index en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE (block_index_frame s en bs Entry R0) Exec)as RowsF.
destruct(registered_account_read_mark en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
apply(block_index_frame last t bs Exit).
exact(account_witness_index input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L U P Tb RunW ltac:(lia)(block_index_frame fin before bs Next RowsF)).
Qed.
End Qds0.

Module Qds1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaw QbG Qa3 Qrx QdE Qds0 Qas QiI QY QT QU Qav Qbn Qap QZ QbU Qak Qgn Qvq QaVx QQ QFI Qcc Qa2 Qai Qbd Qaf QJ Qac QNN QdI Qaa Qbh QN Qam Qar QG Qad Qan2 Qbdn.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Local Abbreviation allocation:=(index_record_alloc false).

Theorem registered_allocation_index {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
Tables s ->linked_block_index s bs ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->linked_block_index t bs.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Index Run.
destruct Init as(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(pinned:=builder_protected_segments bs tx(old++fresh)).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[(-> & ->)|[(-> & ->)|(r & I & S)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k S).
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index).
{ intros b k q m [P|P] Seg;[exact(Apart b k q m P Seg)|exact(Scratch b k q m P Seg)]. }
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(OwnBuf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a (or_intror(or_intror(ex_intro _ r(conj I Seg)))) Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold contained_word in Cell;[right|left];lia. }
assert(Fb:forall a,contained_word bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a (or_introl(conj eq_refl eq_refl)));unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
refine(covered_index_frame s t bs hp top old fresh _ (fun b len=>forall a,contained_word b len a ->memory t a=memory s a)
H Ptr (proj1 Span) ltac:(lia) Dom Byte Bl G Fb _ (fun b len x K=>K x) Index).
intros r I b k Seg x;exact(RowWords r (in_or_app _ _ _ (or_introl I)) b k x Seg).
Qed.
Theorem initialized_account_miss_index input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
linked_block_index s bs ->evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->linked_block_index t bs.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align R0 Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
pose proof(initialized_registered_prior_account input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia))as Ready.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(initialized_prior_account_index input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia)(block_index_frame s g bs En R0))as Rm.
apply(block_index_frame z t bs Exit).
exact(registered_allocation_index start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Full A) B Low Hi Align Key (Frame m a After Ready)(block_index_frame m a bs After Rm)Alloc).
Qed.
End Qds1.

Module Qblt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaQG Qa1W Qaw QbG QVH Qd0 Qds1 Qas Qh8 QY QT QU Qbn Qap QZ Qak Qgn QaKB Qep QaO1 Q1U Qa4s QQ QFI Qcc QKD Qab Qai Qbd ProtectedGlobal QJ QaY Qac QNN QdI Qaa QaH Qam QG Qad Qbdn.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).

Theorem initialized_idx_start_account_linked input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out account_scan_body x ->reached account_scan_body x index_body en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
(forall aw,has_word x(strlit "aw")aw ->gas_cell x tx 16=Word aw) ->
runtime_message_tables x bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->Tables en ->
aligned 3 buf ->index_message_separation en msg ->
linked_block_index en bs ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->linked_block_index t bs.
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable R0 Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(Inv:=fun u=>Tables u /\index_message_separation u msg /\linked_block_index u bs).
assert(Transfer:forall u v,state_frame v=state_frame u ->Inv u ->Inv v).
{ intros u v E(Tu & Su & Ru);exact(conj(Frame u v E Tu)(conj(index_separation_same_frame u v msg E Su)(block_index_frame u v bs E Ru))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
refine(proj2(proj2(Transfer (state_frame t) t (eq_sym(Id t)) _))).
refine(account_index_from_miss en buf Inv Me _ _ t ret KB (Transfer en _ (Id en)(conj Init(conj Stable R0))) Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(builder_key_piece_frame a b buf p Piece (proj1 Ma) Key ltac:(pose proof(w2n_lt tx);lia) Ev))|].
apply(Transfer b _ (Id b));destruct(Transfer (state_frame a) a (eq_sym(Id a)) Ta)as(Ta' & Sa & Ra).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb & Fd & Words).
split;[exact Tb|split;[exact(index_piece_separation a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev)|]].
destruct(proj1 Ta')as(h & os & fs & ws & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
assert(Own:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro k';refine(ProtectedGlobal.globals_check_sound k' _ (routine_keeps_global_sound k' 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
refine(covered_index_frame a b bs h h os (fs++ws) owns (fun c len=>w2n c+len<=w2n buf \/w2n buf+64<=w2n c)
H _ (N.le_refl _) ltac:(lia) Dom Byte Block _ (or_introl Low) _ _ Ra).
+ unfold heap_ptr_at;now rewrite G.
+ now rewrite app_assoc.
+ intros r Ir c len Seg;apply or_comm;exact(proj2(proj1 Gr r ltac:(apply in_or_app;left;apply in_or_app;auto))buf 64 c len Own Seg).
+ intros c len y Sep C;unfold contained_word in C;apply Words;lia.
- intros a b v Reach Key Ta Ev.
destruct(account_index_miss_key start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx (proj1 Init) KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out a _ D Root OA),
<-(output_descendant_nibble_origin input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en (builder_read_bind false)a)in Reach.
pose proof(reached_return_time _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _ (Id b));destruct(Transfer (state_frame a) a (eq_sym(Id a)) Ta)as(Ta' & Sa & Ra).
destruct(initialized_separated_account_miss input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))as(Tb & Sb).
exact(conj Tb(conj Sb(initialized_account_miss_index input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ra Ev ltac:(lia)))).
Qed.
End Qblt.

Module Qco1.
Import QdsW QkC.
Import QpS.
Import QU8.
Import Qap1 QXf Q1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qat8 QaIS Qatv QaH Qaw QY Qas Qbn QU QbB Qh8 QjU QbZ Qfe QyC Qaf Qa7 QdL QgO Qaj QZ Q0M QatR Qbh QNN QJ.
Import alignment.
Import QaG9 QrB Qep Q1U QaIR QOr QaFr QaDN Qrx Qd0 Qcc Qap Qai QaY Qej.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import QaHa QaJB.
Import panLang.
Import QaSK QPC Qcu QfP Qah QKD QrB QNN Qbj QaJ QlX Qdu Qbe Qbw QaS Qa2 QaM.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import QwB QGi.
Import Qui QIz QbI QaH Qar Qam Qad Qfy.

Import QaUR QaVD Qa51 Qtd QvG QpS Q1U QaQ Qhz.

 

Import Qblq QBq QcC0 Qok Qaz.

Import Qsg QaE1 Quk QdsX QdsY Qblr Qpm Qtp Qlf.
 
Import Qavg.
Import Qgn Qbls Qblt Qbdn Qar6 QQe.
 
Theorem handoff_interval input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):
let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->message_warm_order u msg in
let Carry:=fun u=>source_carry b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n slab<=w2n p /\ w2n p+k<=w2n slab+len0) ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->WarmAt b ->Carry b ->
evaluate(builder_incorporation_call,b)=(None,final) ->
exists mid,reached builder_incorporation_call b storage_outer_tail mid /\(Inv mid /\(linked_block_index b bs ->linked_block_index mid bs) /\WarmAt mid /\Carry mid /\storage_outer_snapshot b mid tx /\(block_outer_empty b bs ->block_outer_empty mid bs) /\builder_rows_carry b bs bo arr tx buf lo mid /\(forall a,contained_word tx 72 a ->memory mid a=memory b a)) /\
(withdrawal_empty_outer mid ->state_frame final=state_frame mid) /\exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last.
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,state_frame(state_frame a)=state_frame a)by(intros [];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia).
destruct Ord as(OrdA & OrdB);pose proof(conj OrdA OrdB:storage_key_order bs tx)as Ord.
assert(K88:88<=w2n(block_key_address bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(block_key_address bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(block_key_address bs)<=w2n bo)by lia.
assert(Move:forall u v,state_frame v=state_frame u ->Carry u ->Carry v).
{ intros u v E;exact(source_carry_frame u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(block_key_address bs)+52<=w2n p).
{ intros p l S;specialize(Above p l S);lia. }
refine(builder_indexed_account_storage_handoff_carry input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(linked_block_index b bs ->linked_block_index u bs) /\WarmAt u /\Carry u /\storage_outer_snapshot b u tx /\(block_outer_empty b bs ->block_outer_empty u bs) /\builder_rows_carry b bs bo arr tx buf lo u /\(forall a,contained_word tx 72 a ->memory u a=memory b a))
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _ (conj (fun I=>I)(conj Warm(conj Seed(conj(storage_outer_snapshot_start b tx)(conj(fun H=>H)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl))))))) Run).
- intros u v E(Link & Mu0 & Src & Snap & Emp & (C1 & C2 & C3 & C4) & C5);split;[intro R;exact(block_index_frame u v bs E(Link R))|];split;[intros Eq Fit;change(message_warm_order(state_frame v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(storage_outer_snapshot_frame b u v tx E Snap)|];split;[intros EB;exact(block_empty_frame u v bs E(Emp EB))|];split;[split;[exact(storage_index_protected_frame u v bs tx buf arr E C1)|split;[exact(represented_rows_frame u v bs _ E C2)|split]]|].
+ intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+ intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link & Mu0 & Src & Snap & Emp & (Cu & C2 & C3 & C4) & C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X & _ & Ru & _) & _) & Ret & _);destruct Iz as(((Y & _ & Rz & _) & _) & _).
destruct Tx as(X0 & _ & R0 & _).
pose proof(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1(registered_scan_with_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(account_vector_index start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base
(reached_trans _ _ _ _ _ _ Root Sys) Tg Lk Build (reached_trans _ _ _ _ _ _ Xr At) Ex Msg
(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ru)) _ (Link Rb0)).
intros key K;destruct(account_scan_reusable_key start x u f cmd key bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first (proj1 M)
(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))) Tg At K Cap Rx)as(h & r & Ptr & Row & Field & W & Read).
destruct(scan_table_descriptor_retains_row x u bs tx msg fence first owns (proj1(proj1 Ru)) Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(scan_vector_message start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(vector_call_protected_tx72_outer start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer & Em) & P1 & T1).
destruct(cv_rows_step start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2 & Wz & Bz).
split;[exact(cv_carry_step start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(storage_outer_snapshot_step b u z _ _ tx Snap Ex Outer)|].
split;[intros EB;exact(Em(Emp EB))|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link & Mu0 & Src & Snap & Emp & (Cp & C2 & C3 & C4) & C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(account_index_entry_frame start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)builder_key=Some(ValWord buf))by(change(FLOOKUP(globals(state_frame u))builder_key=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame u))nibble_key=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(indexed_account_scan_frame(state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(account_workspace_frame(state_frame caller)u bs tx buf arr msg owns X eq_refl Mk)as(_ & Xb & Xp & IndexCov & _).
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(indexed_account_scan_frame(state_frame fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0 & _ & R0 & _).
pose proof(runtime_tables_with_packet x _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1(registered_scan_with_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R0))))as Rx.
pose proof(storage_index_protected_frame(state_frame caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(block_index_frame fin _ bs (Id fin)).
exact(initialized_idx_start_account_linked input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx
(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ru)) Align
(index_separation_same_frame(state_frame caller)u msg eq_refl Sc) (block_index_frame(state_frame caller)u bs eq_refl (Link Rb0)) Ev Ct).
}
destruct TxK as(X1 & _ & R1 & _).
destruct(cidx_rows_step input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap
(registered_scan_with_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 R1)) Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2 & Wf & Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(message_warm_order fin msg);exact(scan_index_message input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov Ru Align
(index_separation_same_frame(state_frame caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _ (Id fin)).
destruct Ru as(RegU & SpanU & SepU & _).
exact(index_carry input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88) slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia) IndexCov
(conj RegU(conj SpanU(conj SepU(conj eq_refl(storage_index_origin_frame u u eq_refl))))) Align
(index_separation_same_frame(state_frame caller)u msg eq_refl Sc)(represented_rows_frame(state_frame caller)u bs _ eq_refl C2)
K88 KBo24 BoArr128 ArrBuf Above (Move (state_frame caller) u eq_refl Src) Ev Ct). }
enough(PT:(transaction_outer_words u fin tx /\(block_outer_empty u bs ->block_outer_empty fin bs)) /\storage_index_protected(state_frame fin)bs tx buf arr /\(forall a,contained_word tx 72 a ->memory fin a=memory(state_frame caller)a)).
{ destruct PT as((Outer & Em) & PT1 & PT2);split.
{ apply(storage_outer_snapshot_frame b fin _ tx (Id fin)).
exact(storage_outer_snapshot_step b u fin _ _ tx (storage_outer_snapshot_frame b (state_frame caller) u tx eq_refl Snap) Ev Outer). }
split;[intros EB;exact(block_empty_frame fin _ bs (Id fin)(Em(block_empty_frame _ u bs eq_refl(Emp EB))))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(storage_index_protected_frame fin(state_frame fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(idx_call_protected_tx72_outer input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov Ru Align
(index_separation_same_frame(state_frame caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link & Mu0 & Src & Snap & Emp & (Cp & C2 & C3 & C4) & C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(ccode_rows_step input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2 & Wf & Bf).
split.
{ intro Rb0.
pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X & _ & T & _) & _) & _).
pose proof(indexed_account_scan_frame(state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ru))as Tu.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
apply(block_index_frame fin _ bs (Id fin)).
exact(code_lookup_index u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu (block_index_frame(state_frame caller)u bs eq_refl (Link Rb0)) Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(message_warm_order fin msg).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(indexed_account_scan_frame(state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(account_workspace_frame(state_frame caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(indexed_account_scan_frame(state_frame fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(scan_code_message input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct(output_storage_key_binding input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(Move(state_frame caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _ (Id fin)(proj1(code_lookup_carry u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su
(represented_rows_frame(state_frame caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(transaction_outer_words u fin tx /\(block_outer_empty u bs ->block_outer_empty fin bs)) /\storage_index_protected(state_frame fin)bs tx buf arr /\(forall a,contained_word tx 72 a ->memory fin a=memory(state_frame caller)a)).
{ destruct PT as((Outer & Em) & PT1 & PT2);split.
{ apply(storage_outer_snapshot_frame b fin _ tx (Id fin)).
exact(storage_outer_snapshot_step b u fin _ _ tx (storage_outer_snapshot_frame b (state_frame caller) u tx eq_refl Snap) Ev Outer). }
split;[intros EB;exact(block_empty_frame fin _ bs (Id fin)(Em(block_empty_frame _ u bs eq_refl(Emp EB))))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(indexed_account_scan_frame(state_frame caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(account_workspace_frame(state_frame caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(indexed_account_scan_frame(state_frame fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(storage_index_protected_frame(state_frame caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(storage_index_protected_frame fin(state_frame fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(get_code_call_protected_tx72_outer input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.

Theorem handoff_sources input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):
let Carry:=fun u=>source_carry b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
message_warm_order b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->
evaluate(builder_incorporation_call,b)=(None,final) ->
exists mid,reached builder_incorporation_call b storage_outer_tail mid /\(Inv mid /\(linked_block_index b bs ->linked_block_index mid bs) /\message_warm_order mid msg /\Carry mid /\storage_outer_snapshot b mid tx /\(block_outer_empty b bs ->block_outer_empty mid bs) /\builder_rows_carry b bs bo arr tx buf lo mid /\(forall a,contained_word tx 72 a ->memory mid a=memory b a)) /\
(withdrawal_empty_outer mid ->state_frame final=state_frame mid) /\exists last ret,evaluate(storage_outer_tail,mid)=(Some(panSem.Return ret),last) /\state_frame final=state_frame last /\clock final=clock last.
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed Run.
assert(Above:forall p k,sources p k ->w2n buf+64<=w2n p).
{ pose proof(proj1(proj1 Seed))as(h & os & fs & ws & _ & _ & _ & _ & HT & _).
intros p l S;destruct(Inside p l S);lia. }
destruct(handoff_interval input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above (fun _ _=>Warm) Seed Run)
as(mid & Site & (At & Link & Order & Rest) & End).
exists mid;exact(conj Site(conj(conj At(conj Link(conj(Order eq_refl Fit)Rest)))End)).
Qed.
End Qco1.

Module Qavh.
Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qpm Qrt Qa4r.
Import QaKc QqS.
Import QbwY QaQ Qhz.

 

Import QbAH QbEu QaPg QbSK QBq QaP7 Qok Qaz Qh1.
Import Qamk Qtd QacP Qaa2 QfO QkL QaVC.

Import QqE Qdh Qavg.

 
Definition stable_source_rows {F}(s:state 64 F)bs tx sources:=
exists h os fs,List.Forall2(represents_block_row s bs)block_rows os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\
(forall r,List.In r(os++fs) ->reusable_instance_ready s h r) /\
(forall r,List.In r(os++fs) ->apart_from(storage_iterator_segments sources)r) /\block_outer_empty s bs.

Lemma stable_source_empty {F}(s:state 64 F)bs tx sources:
stable_source_rows s bs tx sources ->block_outer_empty s bs.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & E);exact E. Qed.

Lemma stable_source_match {F}(s:state 64 F)bs tx sources h os fs:
stable_source_rows s bs tx sources ->
List.Forall2(represents_block_row s bs)block_rows os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s h r) ->
forall r,List.In r(os++fs) ->apart_from(storage_iterator_segments sources)r.
Proof.
intros(h0 & os0 & fs0 & B & T & R & Apart & _) Bl Tr Ready.
assert(Eo:os0=os)by(exact(reusable_rows_unique s h0 h bs _ _ _ B Bl
(fun r I=>R r(in_or_app _ _ _(or_introl I)))(fun r I=>Ready r(in_or_app _ _ _(or_introl I))))).
assert(Ef:fs0=fs)by(exact(reusable_rows_unique s h0 h tx _ _ _ T Tr
(fun r I=>R r(in_or_app _ _ _(or_intror I)))(fun r I=>Ready r(in_or_app _ _ _(or_intror I))))).
now subst os0 fs0.
Qed.

Lemma stable_source_step {F}(s t:state 64 F)bs tx sources h os fs:
stable_source_rows s bs tx sources ->
List.Forall2(represents_block_row s bs)block_rows os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->reusable_instance_ready s h r) ->
w2n bs+72<dimword 64 ->w2n tx+72<dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept(start_kept bs tx(os++fs))s t ->
stable_source_rows t bs tx sources.
Proof.
intros St B T R LB LT D Byte Keep.
exists h,os,fs;split;[|split;[|split]].
- exact(represents_list_kept s t bs _ _ 72 D LB block_row_offsets
(fun a C=>Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)B).
- exact(represents_list_kept s t tx _ _ 72 D LT tx_record_offsets
(fun a C=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)T).
- exact(rows_kept_ready s t h h bs tx _ D Byte(N.le_refl _) Keep R).
- split;[exact(stable_source_match s bs tx sources h os fs St B T R)|].
refine(block_empty_keep s t bs _ 72 os h B (fun r I=>R r(in_or_app _ _ _(or_introl I))) LB ltac:(lia)
(or_introl(conj eq_refl eq_refl)) _ Keep(stable_source_empty s bs tx sources St)).
intros q I _ _;right;right;exists q;split;[apply in_or_app;now left|left;split;reflexivity].
Qed.

Lemma stable_source_writer {F}(s t:state 64 F)bs tx msg fence first owns X sources:
runtime_tables_owning s bs tx msg fence first owns ->
covers_runtime_lookup s bs tx msg owns X ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
stable_source_rows s bs tx sources ->stable_source_rows t bs tx sources.
Proof.
intros(h & old & fs & ws & H & _ & _ & B & T & MF & Fst & Limit & _ & _ & Bl & Tr & W & Group & _) Cover D Byte Keep St.
specialize(Cover h old fs ws H Bl Tr W Group).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os & tail & Bo & _ & ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
refine(stable_source_step s t bs tx sources h os fs St Bo Tr
(fun r I=>proj1(proj1 Group r(Incl r I))) _ _ D Byte _);try(pose proof(w2n_lt h);lia).
intros b n a Owned C.
assert(Cell:lookup_layout_cell bs tx msg(((os++tail)++fs)++ws)a).
{ destruct Owned as[(-> & ->)|[(-> & ->)|(r & I & S)]].
- left;unfold contained_word in *;lia.
- right;left;exact C.
- right;right;right;exists r,b,n;exact(conj(Incl r I)(conj S C)). }
destruct(Cover a Cell)as(p & k & A & L);exact(Keep p k a A L).
Qed.
Import QYn.

Lemma stable_source_frame {F}(s t:state 64 F)bs tx sources:
state_frame t=state_frame s ->stable_source_rows s bs tx sources ->stable_source_rows t bs tx sources.
Proof.
intros Frame (h & os & fs & B & T & R & Apart & Em). exists h,os,fs;split;[|split;[|split]].
- change(List.Forall2(represents_block_row(state_frame t)bs)block_rows os);now rewrite Frame.
- change(List.Forall2(represents_block_row(state_frame t)tx)tx_rows fs);now rewrite Frame.
- intros r I;exact(reusable_ready_frame s t h r Frame(R r I)).
- exact(conj Apart(block_empty_frame s t bs Frame Em)).
Qed.

Lemma stable_source_seed {F}(s:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) sources:
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/storage_iterator_segments sources b n) ->
block_outer_empty s bs ->stable_source_rows s bs tx sources.
Proof.
intros(h & old & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _ & Group & _) Em.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os & tail & Bo & _ & ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
exists h,os,fs;split;[exact Bo|split;[exact Tr|split]].
- intros r I;exact(proj1(proj1 Group r(Incl r I))).
- split;[|exact Em];intros r I b n c k S;exact(proj2(proj1 Group r(Incl r I))b n c k(or_intror S)).
Qed.
End Qavh.

Module QcWO.
Import QbgR QZh QXf.
Import QBL QMw QkC.
Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qpm Qrt Qa4r.
Import QaKc QqS.
Import QbwY Qtd Qamk QaVC QaQ Qhz.

 

Import QbAH QBq QaP7 QbEu Qok Qaz Qh1.
Import QIl Qb5z Qye Qdh QpS.

 
Import Qavh QaPg.
Theorem returning_stable_tail(initial scan last baseline bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv hp outer sources(wlo:N):
let Carry:=fun X u=>storage_iterator_rows u hp sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\stable_source_rows u bs tx sources /\(message_warm_order scan msg ->scan_headers u msg) /\scan_payload scan u bs pl msg X /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a)) in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\Carry X u) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial storage_outer_tail scan ->Inv scan ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp outer sources ->88<=w2n(block_key_address bs) ->w2n bo+88<=w2n arr ->
(forall (vs:list(panSem.v 64)) p ls rt,lookup_code guest_table(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached storage_outer_tail scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,has_word s(strlit "addr")a ->indexed_transaction_address s tx a) ->Inv t) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(returning_storage_tail_at_items initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R & P & St & Hdr & Payload & (Q & Rw & Wy & W24) & Tx);split;[exact(storage_iterator_rows_frame u v hp sources X E R)|split;[exact(builder_storage_peer_frame u v bs bo buf _ E P)|split;[exact(stable_source_frame u v bs tx sources E St)|]]].
split;[intro Seed;exact(scan_headers_frame u v msg E(Hdr Seed))|split;[exact(scan_payload_frame scan u v bs pl msg X E Payload)|split]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(storage_index_protected_frame u v bs tx buf arr E Q)|split;[exact(represented_rows_frame u v bs _ E Rw)|split]].
+ intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name(R & P & St & Hdr & Payload & (Q & Rw & Wy & W24) & Tx);split;[exact(storage_iterator_rows_kept u v hp sources X R D B W)|split].
+ refine(indexed_storage_peers_after_writer u v bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns X _ (proj1 Tu)(proj1 Tv) Work Order Floor Low Before Fit (proj1(proj2 Tu)) _ P W Name).
intros b len (row & Member & Width & Seg);exact(proj2(R row Member Width)b len Seg).
+ split;[exact(stable_source_writer u v bs tx msg fence first owns X sources (proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work)))) D B W St)|].
split;[intro Seed;exact(scan_headers_kept u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(scan_payload_writer scan u v bs pl msg tx buf arr owns X Order D B W Work Payload)|]].
split;[|intros a Ca;rewrite(owns_kept_tx72 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(storage_index_protected_step u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_ & _ & Prefix & _ & _).
split;[exact(owns_kept_rows u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(registered_scan_with_tables u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
* intros y G Ly Ky;unfold contained_word in G.
rewrite(W _ _ y Prefix ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold contained_word;lia) Ly Ky).
* intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _ (bo+n2w off)%w Prefix ltac:(unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0 & T0 & _) & _) & _).
destruct Ii as(_ & _ & Snapshot).
destruct Ix as(((Xi & Ti & Wi & RowsI & _) & _) & _).
apply(directory_iteration_slot_owned initial scan inner x en bs tx msg fence first owns hp outer sources X slot (proj1 M) Root Inner Item At Sl (proj1(proj1 T0)) Dir Snapshot).
+ intros row In Width Local;exact(proj1(RowsI row In Width)).
+ intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part) W).
Qed.
End QcWO.

Module Qco2.
Import QbgR QZh QXf.
Import QU.
Import QBL QMw QkC.
Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa2 Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import Qbb QLT Q82 Qej Qql Qah.
Import Qh1 Qye Qrx QVH QG.
Local Abbreviation alloc_body:=(index_record_alloc true).
Example storage_alloc_globals:
keeps_key(strlit "bs")after_init_name alloc_body=true /\keeps_key(strlit "ts")preserves_transaction_pointer alloc_body=true.
Proof. split;reflexivity. Qed.
Import Qbn Qaw Qye ProtectedGlobal Qab QZ QCc Qakv QdI Q1U QrB Qep QauE QgZ QhT.
Import panLang.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qhz Qaff Q7J Qh2 QdL Q1U QrB Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Local Example directory_tail_index_entry:FLOOKUP guest_table(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_idx_start_storage,Comb [One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qpm Qrt Qa4r.
Import QaKc QqS.
Import QbwY QaQ Qhz.

 

Import QbAH QbEu QaPg QbSK QBq QaP7 Qok Qaz Qh1.
Import Qamk Qtd QacP Qaa2 QfO QkL QaVC.

 
Import Qavh QcWO.
Theorem initialized_stable_tail input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop) lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys storage_outer_tail scan ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\stable_source_rows u bs tx sources /\(message_warm_order scan msg ->scan_headers u msg) /\scan_payload scan u bs pl msg X /\(builder_rows_carry bentry bs bo arr tx buf wlo u /\(forall a,contained_word tx 72 a ->memory u a=memory bentry a))) /\index_message_separation u msg) /\index_scan_observations baseline u tx wanted /\storage_outer_snapshot scan u tx in
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
storage_iterator_directory scan tx hp0 outer sources ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(block_key_address bs) ->
(forall s X,reached storage_outer_tail scan (function_body guestFn_idx_start_storage)s ->Inv s ->Tables X s ->account_scan_workspace s bs tx buf arr msg owns X ->scan_payload scan s bs pl msg X ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->scan_payload scan t bs pl msg (read_mark_regions s t X)) ->
evaluate(storage_outer_tail,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
refine(returning_stable_tail start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo M (declaration_base _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At) Entry Order Floor ltac:(unfold sourceBase in Low;lia) Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof Live as(((X & Ts & Work & Rows & G & St & Hdr & Cache & ((Prot & Rws & Wy & W24) & TxS)) & Stable) & Obs & Snap).
assert(KB:FLOOKUP(globals s)builder_key=Some(ValWord buf))by(rewrite(system_builder_key_frame sys s _ (path_code _ _ (proj1 M) _ _ Sys)(reached_trans _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S & NextData).
destruct Ts as(Reg & Cov & Sep & Header).
assert(Room:forall h,heap_ptr_at s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_ & h0 & parts & records & zones & old & fresh & ix & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-;lia. }
pose proof(reached_return_time _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(start_kept_geometry s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)
as(hu & os0 & r72 & fs & Hu & B0 & B72 & Tr & Rd & TxHu & Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=block_key_address bs /\len=receipt_region_size(block_key_address bs)arr).
set(extra:=fun b len=>(storage_iterator_segments sources b len \/start_kept bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])(os0++[r72]))
by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->reusable_instance_ready s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->instance_ready s hu r).
{ pose proof(proj2(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq & parts0 & records0 & zones0 & old0 & fresh0 & ix0 & Hq & _ & Bp & _ & Gp & StrongP & _).
assert(Ehq:hq=hu)by(unfold heap_ptr_at in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(reusable_bound_rows_agree s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,heap_ptr_at s hp ->retained_read_row s hp bo bo bs r ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->segment_apart b len buf 64) /\apart_from extra r /\apart_from extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1 & A1 & R1 & I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2 & A2 & R2 & I2).
assert(Ehp:hp=hu)by(unfold heap_ptr_at in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(reusable_address_unique s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_ & (_ & S1) & _);destruct B72 as((_ & S2) & _);change(gas_cell s bs 72=Word(table_address r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len [[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold receipt_region_size;lia]|split;[intros b len [[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold receipt_region_size;lia]|split]].
- intros b len c w [[C|C]|(-> & ->)] Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w [[C|C]|(-> & ->)] Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1 & _).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold receipt_region_size;lia. }
destruct(indexed_workspace_with_scope input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra (scan_live_regions s sources) D Sys (reached_trans _ _ _ _ _ _ At Here) U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W))))) Room Header Sep Cov KeyAt Both
(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[
left;left;exact C0|
right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|
right;left;exact C0])) S E ltac:(lia))as((Wt & Post) & StableT & Observed & Outer & Kept & NewGeometry & Moved & Row72 & MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(storage_iterator_rows_extend s t hp0 sources X (read_mark_regions s t X) Rows Dom Byte (fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(builder_storage_peer_subset t bs bo buf extra(storage_iterator_segments sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(storage_index_protected_start s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(block_key_address bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold contained_word,receipt_region_size;lia. }
assert(WyT:forall y:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))y ->wlo<=w2n y ->w2n(block_key_address bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold contained_word in Gy;rewrite(GCell y ltac:(lia) ltac:(lia));exact(Wy y ltac:(unfold contained_word;lia) Ly Ky). }
assert(W24T:forall off,16<=off /\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia) ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,contained_word tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow & MovedIx).
assert(KeepStart:owns_kept(start_kept bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(indexed_storage_workspace_layout t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(read_mark_regions s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & NameT & SizeT & (LiveT & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _ & _).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_ & _ & ApRow & _).
assert(Bt:List.Forall2(represents_block_row t bs)block_rows os0).
{ apply(represents_list_kept s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia) block_row_offsets);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->reusable_instance_ready t hpt r).
{ intros r I;apply(rows_kept_ready s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:rows_at_base t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1 & o2 & B1' & B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(reusable_rows_unique t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(fresh_instance_is_reusable t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(reusable_address_unique t hp' hpt r' row(fresh_instance_is_reusable t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(fresh_instance_is_reusable t hpt row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(gas_cell t bs 72=Word(table_address r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(StT:stable_source_rows t bs tx sources).
{ refine(stable_source_step s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:message_warm_order scan msg ->scan_headers t msg).
{ intro Seed.
refine(scan_headers_moved s t bs tx msg fence first owns buf Runtime (Hdr Seed) (conj Grow MovedIx) MsgPeer _).
pose proof Runtime as(hh0 & oss & fss & wss & PtrR & _ & _ & _ & _ & _ & MFR & FHR & _).
apply(scan_message_words s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
exact(conj(conj(ex_intro _ (read_mark_regions s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj StT(conj HdrT(conj(NextData t v E)(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT)))))))))StableT)(conj(scan_observations_trans baseline s t tx wanted Obs Observed)(storage_outer_snapshot_step scan s t _ _ tx Snap E Outer))).
Qed.
End Qco2.

Module QcWP.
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
Import Qtp.
Import QHx.
Import QFL.
Import Qep.
Import Qai.
Import Qap.
Import Qcc.
Import Qd0.
Import QZh.
Import Qlf.
Import Qak.
Import Qaz.
Import QbG.
Import Qbn.
Import Qh1.
Import QbE.
Import Qaj5 Qam QaD Qad QZ Qar QaG QbB QbZ QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae Qare Qan1 QaaL Qaps QR7 Qanz Qapr Qds Qcw Qd9 QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Open Scope N_scope.
Import Qaum Qu6 QaS Qa2 QaJ Qbe QaD QdK Qas Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QY QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qah Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI Qhz Qui Qat9 QaBx.
Import QaX Qu7 Qyq.
Import Qavg QaQ Qgo QqE QZ Qh1 QKa.

Theorem publish_block_outer {F}(s t:state 64 F)bs tx msg fence first owns packet bytes:
runtime_tables_owning s bs tx msg fence first owns ->owns packet bytes ->96<=bytes ->
w2n msg+176<=w2n packet ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
transaction_fields_after_record s tx ->block_outer_empty s bs ->
transaction_fields_after_record t tx /\block_outer_empty t bs.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)
Own Len Msg Keep Fields Empty.
pose proof(Bounds packet bytes Own)as(_ & _ & End);pose proof(w2n_lt h).
set(K:=fun b n=>segment_apart packet bytes b n).
assert(Kept:owns_kept K s t).
{ intros b n a S C;apply Keep;intros i Li E;subst a;unfold contained_word in C.
rewrite frame_slot_offset in C by lia;unfold K,segment_apart in S;lia. }
split.
- apply(transaction_field_floor_frame s t tx Fields).
intros spec I;exact(kept_gas_cell s t K tx 72 _ Kept ltac:(right;lia)(tx_record_offsets spec I)ltac:(lia)).
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix & tail & B & _ & ->).
assert(Incl:forall q,List.In q prefix ->List.In q(((prefix++tail)++fs)++ws)).
{ intros q I;apply in_or_app;left;apply in_or_app;left;apply in_or_app;now left. }
refine(block_empty_keep s t bs K 80 prefix h B (fun r I=>proj1(proj1 Group r(Incl r I))) ltac:(lia) ltac:(lia)
ltac:(right;lia) _ Kept Empty).
intros q I _ _;exact(proj2(proj1 Group q(Incl q I))packet bytes _ _ Own(or_introl(conj eq_refl eq_refl))).
Qed.
End QcWP.

Module QcWQ.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QIl Qdh.
Import Qjm.
Import QQo QbE QnZ QdI QcF Qeh Qds Qa2 Qng QarJ QPe QOB.
Import QBp QgZ QYw.
Definition bounded_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor (fence:word 64) packet bytes:=
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>catalog_reads_before s hp dir parts records zones(w2n fence) /\
forall ad k p len,records ad ->zones ad k p len ->w2n p+len<=w2n fence).
Import QbiC Qhz.

 
Theorem register_scan_from_warm_order_slab {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(h0:word 64):
runtime_tables_owning s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->heap_ptr_at s h0 ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence(w2n h0-w2n fence)).
Proof.
intros Tables Own Gap H0 (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX) A K.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tx & Fence & After & Top & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H,H0;rewrite H in Ptr;injection Ptr as <-;rewrite H in H0;injection H0 as E0;subst h0.
set(more:=protect_early_region parts fence (w2n hp-w2n fence)).
destruct(protect_catalog_later_region s hp dir parts records zones fence (w2n hp-w2n fence) Dir (proj1 Reads) Zones ltac:(lia) ltac:(lia) ltac:(lia))as(D & Slab).
assert(Ret:forall p len,catalog_protected_region parts records zones p len ->catalog_protected_region more records zones p len).
{ intros p len R;exact(retain_catalog_region _ _ _ _ _ _ _ R). }
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[apply(protected_inside_region _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|]|exact Slab].
exact(warm_catalog_from_later_region s hp more records zones msg fence first bs tx owns Tables H Slab A K).
Qed.
End QcWQ.

Module QcWR.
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
Import Qaz QbX Qb4 Qd1 QY Qap.
Open Scope N_scope.

Import alignment.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaw QY QT QU Qb4 QZ QaE Qfx Qdh QQ Qab Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.

Open Scope N_scope.

Import Qbh Qa3 Qbe Qb8 Qcr QaS QaX QaQ.
Import QkL QiJ Qil.
Import Qu6 QGA QfI Qtj.
Import QIl Qdh.
Import Qjm.
Import QQo QbE QnZ QdI Qeh Qds Qa2 Qng QarJ QPe QOB.
Import QbiC Qe8 QcF Qe9 Qt3 Qaf1 Qaqw Qcw Qr2.

Import QbiD QcWQ Qhz.

 
Theorem empty_directory_scan_slab {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(h0:word 64):
runtime_tables_owning s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->heap_ptr_at s h0 ->
runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->gas_cell s dir 24=Word(n2w 0) ->
w2n msg+176<=w2n(load_table(memory s)msg 152) ->
w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence(w2n h0-w2n fence)).
Proof.
intros Tables Own Gap H0 Catalog Count.
exact(register_scan_from_warm_order_slab s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns h0 Tables Own Gap H0
(zero_count_bounded_scan s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Gap Count)).
Qed.
End QcWR.

Module Qds2.
Import Qa4.
Import QbO Qpx QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qer Qdw QX9 QaT Qbf Qaq QQ Qct Qlp Q2Q Q2R QHu Qqn Q22 Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import Qa0k QalK QG QJ Qab QaQ Qhg QaH Qby.
Open Scope N_scope.
Import Qa9s Qxl Qea Qel QdZ QZ QbC Qag.
Import RegisteredStackPhrase QaF QaN QvO Qee QYC Qeg QaT QeN Qqr.
Import Qah.
Import Ast.
Import QN QT.
Import Qff.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QGv QZY QaE QiL Qel Qiv Qas QeH.
Import QQf Qht QaW Qbt QeN Qec QY QU Qaf.
Import QaMA QbkI QQF ProtectedGlobal.
Import Qbwo QbMf QbsK Qr7 QbzH Qa9t QjH QgU QaRz Qb1 QbF QbA QcY QaR Qbf QhS.
Import panLang.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Qct Qlp Q2Q Q2R Qae Qad Qel.
Import QHu Qqn Q22 Qx9.
Import QKt Qaj QOz Qug Q6u Q6d.
Import QrS.
Import QbHB Qbwn QAR QpN QuD Qbif QbD.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import QeN QeV Qbf QcY Qec QbF QmZ Qbc Qaa.
Import QaN QL2 Qaaq Qac QaT QaF QeW Qag.
Import QGy.
Import QbK Qno QjH Qkd QaO Qcm Qah Qau.
Import Qpj QaZ QbQ Qba QgU QaB QBT.
Import QaVw QbRh Qur QDZ Qer QDw.
Import QbHF Q4g Qa9t.
Import Base.
Import panSem.
Import Qr7 Qv6 Qbh Qbd QXf Q1b Qdh QaG Qas Qaw QbV QbL Qae.
Import Qn4 QaH0.
Import Qa1J.
Import Qwe.
Import Qjm Qh1.
Import Qam Qj4 Qb2.
Import QY Qad Qeh.
Import Qaj7 QayZ QamJ QaER QaJm QaII QaHY Qh8 Qwr Qar QaX Qdt QdA QcT Qac QU QG QQ QN QT Qaf QJ Qaa.
Import QaJn QbzI QaeD QaH Qao2 QjQ.
Import QbSg Qvq QbZ Q82 QaD.
Import QaP5 Qsg QaE1 Qrt Qhw Qd4 QoW QtD Qai0 QaQ.
Import panProps.
Import QaJ.
Import Qam.
Import Q4q Qaww Qbqw QaE1 Qai0 QaQ Q5y QaS Qeh.
Import list.
Import pan_commonProps.
Import QIl Qdh.
Import lemmas.
Import alignment.
Import Qaj5 Qam Qad Qar QaG QbB QbZ QG Qaa Qab Qae Qare Qan1 Qaps QR7 Qanz Qapr Qcw QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QdK Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6.
Import QaX.
Import Qd0 Qb8 Qbnx Q2o QZh Qah Qtw QaJo.
Import QbeI.
Import Qbh Qbn QbU Qas Qbqu QiI QbnN Qe3.
Import QbbC Q5y Qbwp.
Import Qjm Qvq Qbqw.
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.
Import QaT QHI Qcu.
Import Qac QbQ.
Import QcY QL2 QaZ.
Import Qbf QfP QbA.
Import QbF QeN Qbf1.
Import Qfm QdD QHz.
Import Qur QbCv QaW Qaf ProtectedGlobal Qp4 QJ.
Import Qb3m Qpm QqS Qsg QaE1 Qh1 QBT Qa1J.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qat Qa1 Qhl QcS Qbp QlH QdS Qod Qdy Qcj Qjj.

Import QbT QlM QeJ QdG Qap.
Import QnR QeK QhH QkR QjB Qaj QhG Qbl.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 QbE Qaq Qjq Qax Qbi QB2 Qa6 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL Qb2.
Import QEM.
Import QCz QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QFC QaA QwR.
Import QFx.
Import Qto QAc QsM Qke.
Import QGo.

Import Qd4 Qh6.
Import QyD.
Import QDu QxY QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QoW.
Import Qdn Qb9 Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QkA QuM QGc QiL.
Import QaRz QI6 QHB QGX QAZ Qhw Qy5 QanA QAt QoG Qbk.
Import Qr7 Qahd.
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.
Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT QdA.
Import Qac8 Qal0 Qeh QcF.
Import Qeb QZt Qpd Qdt Qcg.
Import Qhr Qfx QaE Qagz Qb4 QY QaG.

Import QwR.
Import QAY Qb2 QYP Qj4 QkQ.
Import QoW.
Import Qcdq Qre Qahd Qa1J.

Import QbWS QkL Qn4 Qdh Qpm Qar.

 
Theorem tailfin_group_apart {F}(live t:state 64 F)bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources
(hq:word 64)(old2 fresh2 warm2:list table_instance)(owns2:word 64->N->Prop):
runtime_lookup_layout live bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->
memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->
(forall row,List.In row sources ->table_bytes row=32 ->
apart_from(layout_regions(message_table_regions bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row) ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old2 ->List.Forall2(represents_block_row t tx)tx_rows fresh2 ->
List.Forall2(represents_block_row t msg)message_access_rows warm2 ->reusable_instance_group t hq owns2((old2++fresh2)++warm2) ->
forall r,List.In r((old2++fresh2)++warm2) ->apart_from(storage_iterator_segments sources)r.
Proof.
intros Lay Mem Dom Byte Sep Bl2 Tr2 Wa2 G2 r I.
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G & _).
pose proof(preserved_bound_rows live t Mem Dom _ _ _ Bl)as BlT.
pose proof(preserved_bound_rows live t Mem Dom _ _ _ Tr)as TrT.
pose proof(preserved_bound_rows live t Mem Dom _ _ _ Wa)as WaT.
pose proof(preserved_reusable_rows live t Mem Dom Byte _ _ _ G)as GT.
assert(Eo:old2=old).
{ apply(reusable_bound_rows_agree t hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(reusable_bound_rows_agree t hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(reusable_bound_rows_agree t hq hp msg _ _ _ Wa2 WaT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
intros b k c m(q & Iq & W & Sq)Sr.
pose proof(Sep q Iq W c m b k(or_intror(ex_intro _ r(conj I Sr)))Sq)as Ap.
unfold segment_apart in *;lia.
Qed.
End Qds2.

Module QapQ.
Import Qa4.
Import QbO Qpx QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qer Qdw QX9 QaT Qbf Qaq QQ Qct Qlp Q2Q Q2R QHu Qqn Q22 Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import Qa0k QalK QG QJ Qab QaQ Qhg QaH Qby.
Open Scope N_scope.
Import Qa9s Qxl Qea Qel QdZ QZ QbC Qag.
Import RegisteredStackPhrase QaF QaN QvO Qee QYC Qeg QaT QeN Qqr.
Import Qah.
Import Ast.
Import QN QT.
Import Qff.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QGv QZY QaE QiL Qel Qiv Qas QeH.
Import QQf Qht QaW Qbt QeN Qec QY QU Qaf.
Import QaMA QbkI QQF ProtectedGlobal.
Import Qbwo QbMf QbsK Qr7 QbzH Qa9t QjH QgU QaRz Qb1 QbF QbA QcY QaR Qbf QhS.
Import panLang.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Qct Qlp Q2Q Q2R Qae Qad Qel.
Import QHu Qqn Q22 Qx9.
Import QKt Qaj QOz Qug Q6u Q6d.
Import QrS.
Import QbHB Qbwn QAR QpN QuD Qbif QbD.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QY.
Import Q0X Qbp Qao.
Import QcX Qaj.
Import Qax.
Import QeN QeV Qbf QcY Qec QbF QmZ Qbc Qaa.
Import QaN QL2 Qaaq Qac QaT QaF QeW Qag.
Import QGy.
Import QbK Qno QjH Qkd QaO Qcm Qah Qau.
Import Qpj QaZ QbQ Qba QgU QaB QBT.
Import QaVw QbRh Qur QDZ Qer QDw.
Import QbHF Q4g Qa9t.
Import Base.
Import panSem.
Import Qr7 Qv6 Qbh Qbd QXf Q1b Qdh QaG Qas Qaw QbV QbL Qae.
Import Qn4 QaH0.
Import Qa1J.
Import Qwe.
Import Qjm Qh1.
Import Qam Qj4 Qb2.
Import QY Qad Qeh.
Import Qaj7 QayZ QamJ QaER QaJm QaII QaHY Qh8 Qwr Qar QaX Qdt QdA QcT Qac QU QG QQ QN QT Qaf QJ Qaa.
Import QaJn QbzI QaeD QaH Qao2 QjQ.
Import QbSg Qvq QbZ Q82 QaD.
Import QaP5 Qsg QaE1 Qrt Qhw Qd4 QoW QtD Qai0 QaQ.
Import panProps.
Import QaJ.
Import Qam.
Import Q4q Qaww Qbqw QaE1 Qai0 QaQ Q5y QaS Qeh.
Import list.
Import pan_commonProps.
Import QIl Qdh.
Import lemmas.
Import alignment.
Import Qaj5 Qam Qad Qar QaG QbB QbZ QG Qaa Qab Qae Qare Qan1 Qaps QR7 Qanz Qapr Qcw QUz QbI QD1 QakS QyC Qajq QabK Qh2 Qrx Qdj.
Import Qaum QaQ Qu6 QaS Qa2 QaJ Qbe QdK Qajp Qds Qbj Qa3 QaH QcT QkV Qd9 QbL QbV Qbd.
Import Qng QQe QauD QarJ.
Import Qau9 Qaqh QIz QfI QiB QaaL.
Import QgZ QGA QasT Qapt Qh8 Qby Qar6 Qhh Qdq.
Import QnZ Qaxl Qaw QiJ.
Import QdI QNN QatR Qax9 QjU QgO Qa7 QdL QeX.
Import Qat8 QaGv Qep Q1U.
Import Qhz Qui.
Import Qap1.
Import QU8 QaES.
Import Qavv Qye QaGw.
Import QpS QalL QNE QJ6.
Import QaX.
Import Qd0 Qb8 Qbnx Q2o QZh Qah Qtw QaJo.
Import QbeI.
Import Qbh Qbn QbU Qas Qbqu QiI QbnN Qe3.
Import QbbC Q5y Qbwp.
Import Qjm Qvq Qbqw.
Import Qa9 QGU QT Qat QU QZ Qau Qaq QaB QN QQ Qdk Qaj QaC QaI Qba.
Import QaF QaN QhG QaU QaD QY Qa8 QtG QeK QQl QQx QE2 Qc7.
Import QiK QbO QgE QpE QgH.
Import QaT QHI Qcu.
Import Qac QbQ.
Import QcY QL2 QaZ.
Import Qbf QfP QbA.
Import QbF QeN Qbf1.
Import Qfm QdD QHz.
Import Qur QbCv QaW Qaf ProtectedGlobal Qp4 QJ.
Import Qb3m Qpm QqS Qsg QaE1 Qh1 QBT Qa1J.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import Quy Qat Qa1 Qhl QcS Qbp QlH QdS Qod Qdy Qcj Qjj.

Import QbT QlM QeJ QdG Qap.
Import QnR QeK QhH QkR QjB Qaj QhG Qbl.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 QbE Qaq Qjq Qax Qbi QB2 Qa6 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB QaB QAj QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU.
Import Qaw Qbn QbU Qbd.
Import QaQ QbL Qb2.
Import QEM.
Import QCz QiM.
Import Qhr QyX QA8 QxA QfE Qbb Qah QFC QaA QwR.
Import QFx.
Import Qto QAc QsM Qke.
Import QGo.

Import Qd4 Qh6.
Import QyD.
Import QDu QxY QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QtD QAw.
Import QGv QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII QHZ QHF QoW.
Import Qdn Qb9 Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QIZ Qwe Qxp QwI QkA QuM QGc QiL.
Import QaRz QI6 QHB QGX QAZ Qhw Qy5 QanA QAt QoG Qbk.
Import Qr7 Qahd.
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.
Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT QdA.
Import Qac8 Qal0 Qeh QcF.
Import Qeb QZt Qpd Qdt Qcg.
Import Qhr Qfx QaE Qagz Qb4 QY QaG.

Import QwR.
Import QAY Qb2 QYP Qj4 QkQ.
Import QoW.
Import Qcdq Qre Qahd Qa1J.

Import QbWS QkL Qn4 Qdh Qar.

Import Qds2 QOC QaQ Qpm Qad.

 
Lemma storage_segments_in_heap {F}(s:state 64 F)hp0 sources(Y:word 64->N->Prop):
storage_iterator_rows s hp0 sources Y ->heap_ptr_at s hp0 ->
forall b len,storage_iterator_segments sources b len ->88<=w2n b /\24<=len /\forall hp,heap_ptr_at s hp ->w2n b+len<=w2n hp.
Proof.
intros Rows H b len(r & I & W & S);destruct(Rows r I W)as((Base & Wd & Wide & Live) & _).
destruct(reusable_table_contents_segments s hp0 _ _ _ _ Live Base Wide b len S)as(L & Sz & E).
split;[exact L|split;[exact Sz|intros hp Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;exact E]].
Qed.

 
Theorem tailfin_ext_runtime {F}(live t:state 64 F)bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources hp0
(Y:word 64->N->Prop)(owns:word 64->N->Prop):
runtime_tables_owning t bs tx msg fence first owns ->
runtime_lookup_layout live bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->
memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->
(forall row,List.In row sources ->table_bytes row=32 ->
apart_from(layout_regions(message_table_regions bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row) ->
storage_iterator_rows t hp0 sources Y ->heap_ptr_at t hp0 ->
runtime_tables_owning t bs tx msg fence first(fun b n=>owns b n \/storage_iterator_segments sources b n).
Proof.
intros Tables Lay Mem Dom Byte Sep Rows H0.
apply(runtime_tables_extend t bs tx msg fence first owns _ Tables);[|exact(storage_segments_in_heap t hp0 sources Y Rows H0)].
intros hq o f w Hq Bl Tr Wa G r I.
exact(tailfin_group_apart live t bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources hq o f w owns Lay Mem Dom Byte Sep Bl Tr Wa G r I).
Qed.
End QapQ.

Module QcWS.
Import Base.
Import words.
Import panSem.
Import Qpm QtD Qcob QBp QaX Qbh QaH QaG Qeh Qad Qam Qar.
Open Scope N_scope.

Definition iterator_packet_apart sources (packet:word 64):=
forall b len,storage_iterator_segments sources b len ->segment_apart b len packet 96.










Lemma iterator_rows_above_packet {F}(s:state 64 F)hp sources X packet:
storage_iterator_rows s hp sources X ->
(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
iterator_packet_apart sources packet.
Proof.
intros Rows Above b len(r & Member & Width & Seg);right.
pose proof(reusable_table_start s hp r b len (proj1(Rows r Member Width)) Seg).
specialize(Above r Member Width);lia.
Qed.
End QcWS.

Module Qds3.
Import Base.
Import words.
Import panSem.
Import Qpm QtD Qcob QBp QaX Qbh QaH QaG Qeh Qad Qam Qar.
Open Scope N_scope.
Import Base Classical.
Import QBp.
Import Qadt Q1b Q5g QdI Qhz Qui Qcw QaH Qbh QaJ QaQ Qbw QaS Qa2 Qbe QbL Qad QaG Qam Qeh QaX Qar QaD Qdt QY QU Qae Qt3 QkV Qv4.
Import finite_map.
Import Qa3 Qbd Qby QbV.
Import QaH QaD Qad Qeh Qjm Qar Qam Qh1 QY Qhw Qrt Qac QN QT QJ.
Import QcWS Q1b QXf Qpm.

 
Lemma physical_storage_rows {F}(s:state 64 F)hp sources(Y:word 64->N->Prop)(dir buf packet:word 64):
storage_iterator_rows s hp sources Y ->heap_ptr_at s hp ->iterator_packet_apart sources packet ->
(forall r,List.In r sources ->table_bytes r=32 ->w2n buf<=w2n(table_address r)) ->
storage_iterator_rows s hp sources(first_beacon_physical_regions s dir buf packet).
Proof.
intros Rows H Apart Low row I W;destruct(Rows row I W)as(Ready & _);split;[exact Ready|].
intros b len Seg;left.
exact(first_beacon_storage_row s hp dir buf packet row b len H Ready(Low row I W)Seg(Apart b len(ex_intro _ row(conj I(conj W Seg))))).
Qed.

 
Lemma sources_above_buffer sources(tx buf:word 64):
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->w2n buf+64<=w2n tx ->
forall r,List.In r sources ->table_bytes r=32 ->w2n buf<=w2n(table_address r).
Proof. intros Floor Order r I _;specialize(Floor r I);lia. Qed.
End Qds3.

Module QcWT.
Import Base.
Import words.
Import panSem.
Import Qpm QtD Qcob QBp QaX Qbh QaH QaG Qeh Qad Qam Qar.
Open Scope N_scope.
Import Base Classical.
Import QBp.
Import Qadt Q1b Q5g QdI Qhz Qui Qcw QaH Qbh QaJ QaQ Qbw QaS Qa2 Qbe QbL Qad QaG Qam Qeh QaX Qar QaD Qdt QY QU Qae Qt3 QkV Qv4.
Import finite_map.
Import Qa3 Qbd Qby QbV.
Import QaH QaD Qad Qeh Qjm Qar Qam Qh1 QY Qhw Qrt Qac QN QT QJ.
Import QcWS Q1b QXf Qpm.

Import finite_map.
Import Qds3 QyN Qam Qh1 QZ.

 
Theorem publish_physical_rows {F}(tailfin before:state 64 F)hp0 sources(Y:word 64->N->Prop)(dir buf packet tx:word 64):
storage_iterator_rows tailfin hp0 sources Y ->heap_ptr_at tailfin hp0 ->
(forall r,List.In r sources ->table_bytes r=32 ->w2n packet+96<=w2n(table_address r)) ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->w2n buf+64<=w2n tx ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
storage_iterator_rows before hp0 sources(first_beacon_physical_regions before dir buf packet).
Proof.
intros Rows Hp Above Floor Order Dom Byte Keep Keys.
pose proof(iterator_rows_above_packet tailfin hp0 sources Y packet Rows Above)as Apart.
assert(Seg:storage_iterator_rows tailfin hp0 sources(storage_iterator_segments sources)).
{ intros row I W;destruct(Rows row I W)as(R & _);split;[exact R|intros b len S;exists row;auto]. }
assert(Kept:owns_kept(storage_iterator_segments sources)tailfin before).
{ intros b len a(row & I & W & S)(Lo & Hi);apply Keep;intros i Li E.
pose proof(Apart b len(ex_intro _ row(conj I(conj W S))))as Ap.
pose proof(reusable_table_start tailfin hp0 row b len(proj1(Rows row I W))S)as St.
pose proof(Above row I W)as Ab;pose proof(w2n_lt(table_address row))as Wt.
subst a;rewrite frame_slot_offset in Lo,Hi by lia;unfold segment_apart in Ap;lia. }
assert(HpB:heap_ptr_at before hp0)by(unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact Hp).
exact(physical_storage_rows before hp0 sources _ dir buf packet
(storage_iterator_rows_extend tailfin before hp0 sources _ _ Seg Dom Byte(fun b len X=>X)Kept)HpB Apart
(sources_above_buffer sources tx buf Floor Order)).
Qed.
End QcWT.

Module Qds4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbn QbE Qac Quk QaKK QcWR QapQ QaZh QcWT Qcdp QbSL QqS Qpm Qsg QXf Qr2 QaQ QaH Qn4 Qdh QBp Qad QY Qar QyN QZ Qae Qaw Qas QbXW QJ Qhz QkL Qbh.
Open Scope N_scope.

 
Theorem publish_source_seed {F}(live tailfin before b:state 64 F)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 outer sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
runtime_tables_owning tailfin bs tx msg fence first owns ->
runtime_lookup_layout live bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
memory tailfin=memory live ->memaddrs tailfin=memaddrs live ->be tailfin=be live ->
storage_iterator_directory tailfin tx hp0 outer sources ->
storage_iterator_rows tailfin hp0 sources(storage_iterator_segments sources) ->
heap_ptr_at tailfin hp0 ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r,List.In r sources ->table_bytes r=32 ->
w2n packet+96<=w2n(table_address r) /\
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))r) ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
runtime_catalog_before before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
gas_cell before dir 24=Word(n2w 0) ->
w2n msg+176<=w2n(load_table(memory before)msg 152) ->
w2n(load_table(memory before)msg 152)+88<=w2n(load_table(memory before)msg 160) ->
state_frame b=state_frame before ->
storage_iterator_directory b tx hp0 outer sources /\
storage_iterator_rows b hp0 sources(first_beacon_physical_regions before dir buf packet) /\
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp0-w2n fence) (storage_iterator_segments sources).
Proof.
intros owns bytes Tables Layout Mem Dom Byte Directory Rows H0 Floor Sep Len Msg Buf Db Bb Keep Keys Cat Zero AA AK Frame.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:heap_ptr_at before hp0)by(unfold heap_ptr_at in *;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/ storage_iterator_segments sources p k).
pose proof(tailfin_ext_runtime live tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm sources hp0 _ owns
Tables Layout Mem Dom Byte (fun r I W=>proj2(Sep r I W)) Rows H0)as Et.
pose proof(publish_runtime_tables tailfin before bs tx msg fence first ext packet bytes Et (or_introl Own) Len ltac:(lia) ltac:(lia) Msg Fit
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Db Bb Keep)as Eb.
pose proof(publish_physical_rows tailfin before hp0 sources _ dir buf packet tx Rows H0
(fun r I W=>proj1(Sep r I W)) Floor Buf Db Bb Keep Keys)as Rb.
pose proof(publish_outer_words tailfin before bs tx msg fence first owns packet bytes Tables Own Len ltac:(lia) ltac:(lia) Msg Fit Keep)as O.
assert(Tb:FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
pose proof(storage_iterator_directory_snapshot tailfin before tx hp0 outer sources Directory (conj Db(conj Bb O)) Tb)as DirB.
assert(Above:forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p).
{ intros p k (r & I & W & S);pose proof(reusable_table_start tailfin hp0 r p k (proj1(Rows r I W)) S);pose proof(proj1(Sep r I W));lia. }
assert(Tbuild:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx));now rewrite Frame).
split;[exact(storage_iterator_directory_snapshot before b tx hp0 outer sources DirB (storage_outer_snapshot_frame before before b tx Frame (storage_outer_snapshot_start before tx)) Tbuild)|].
split;[exact(storage_iterator_rows_frame before b hp0 sources _ Frame Rb)|].
split.
- intros p k S;split;[exact(Above p k S)|].
pose proof(proj2(proj2(storage_segments_in_heap tailfin hp0 sources _ Rows H0 p k S))hp0 H0);lia.
- pose proof(empty_directory_scan_slab before bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp0
(runtime_base before bs tx msg fence first owns _ Eb) Own ltac:(lia) Hb Cat Zero AA AK)as Slab.
assert(C:source_carry before before bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp0-w2n fence) (storage_iterator_segments sources)).
{ exact(conj Slab(conj Eb(conj(fun _ _ _ _ _=>eq_refl)(kai_seed before bs pl rows n bo arr tx log buf cell dir floor _ sources Cat Above)))). }
destruct(source_carry_frame before b before bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence _ (storage_iterator_segments sources) Frame C)as(S & E & _ & K).
exact(conj S(conj E(conj(fun _ _ _ _ _=>eq_refl)K))).
Qed.
End Qds4.

Module QcWU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qbn QbE Qac Quk QaKK QcWR QapQ QaZh QcWT Qcdp QbSL QqS Qpm Qsg QXf Qr2 QaQ QaH Qn4 Qdh QBp Qad QY Qar QyN QZ Qae Qaw Qas QbXW QJ Qhz QkL Qbh.
Open Scope N_scope.

Import Qa0E Qds4 QcUJ Qre QQ Qur QkC Qam.

 
Theorem selected_driver_source_seed {F}(tailfin before b:state 64 F)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address (Good:table_instance->Prop):
let P:=fun t=>selected_live bs pl rows n bo arr tx livefloor log kbuf address (BuilderKeyBuffer buf) msg fence first Good t (w2n packet+96) in
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin) ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
runtime_tables_owning tailfin bs tx msg fence first owns ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
runtime_catalog_before before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
gas_cell before dir 24=Word(n2w 0) ->
message_warm_order tailfin msg ->
state_frame b=state_frame before ->
exists hp0 outer sources,heap_ptr_at b hp0 /\message_warm_order b msg /\w2n msg+176<=w2n fence+(w2n hp0-w2n fence) /\
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->table_bytes r=32 ->Good r /\w2n packet+96<=w2n(table_address r)) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
storage_iterator_directory b tx hp0 outer sources /\
storage_iterator_rows b hp0 sources(first_beacon_physical_regions before dir buf packet) /\
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp0-w2n fence) (storage_iterator_segments sources).
Proof.
intros P Ret owns bytes Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:message_warm_order before msg).
{ refine(message_warm_order_frame tailfin before msg ltac:(lia) _ Order).
intros a Within;apply Keep;intros i I E;subst a.
unfold contained_word in Within;rewrite frame_slot_offset in Within by lia;lia. }
assert(Wb:message_warm_order b msg)by(change(message_warm_order(state_frame b)msg);rewrite Frame;exact W).
assert(HeapB:forall q,heap_ptr_at tailfin q ->heap_ptr_at b q).
{ intros q Ptr;change(heap_ptr_at(state_frame b)q);rewrite Frame;change(heap_ptr_at before q).
unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr. }
assert(Space:forall top,heap_ptr_at tailfin top ->w2n msg+176<=w2n fence+(w2n top-w2n fence)).
{ intros top Pt;unfold heap_ptr_at in Pt,H;rewrite H in Pt;injection Pt as <-;lia. }
destruct(classic (exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil))as[(h0 & o & EmptyHp & EmptyDir)|Nonempty].
{ destruct(runtime_tables_with_packet tailfin bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first packet stop Tables)
as(hp & old & fresh & warm & Layout).
exists h0,o,nil;split;[exact(HeapB h0 EmptyHp)|]. split;[exact Wb|split;[exact(Space h0 EmptyHp)|]]. split;[reflexivity|]. split;[intros r []|]. split;[intros r []|split;[intros r q []|]].
exact(publish_source_seed tailfin tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 o nil
Tables Layout eq_refl eq_refl eq_refl EmptyDir ltac:(intros r []) EmptyHp ltac:(intros r []) ltac:(intros r [])
Len Msg Buf Db Bb Keep Keys Cat Zero (proj1 W)(proj2 W) Frame). }
destruct Ret as[FalseCase|Ret];[contradiction|].
destruct(selected_live_heap bs pl rows n bo arr tx livefloor log kbuf address (BuilderKeyBuffer buf) msg fence first Good tailfin _ Ret)
as(live & Live & Mem & Dom & Byte & Heap).
destruct(selected_return_extract bs pl rows n bo arr tx livefloor log kbuf address (BuilderKeyBuffer buf) msg fence first Good tailfin live _ Live Mem Dom Byte Ts)
as(hp0 & outer & sources & hp & old & fresh & warm & Hlive & Directory & Rows & GoodRows & Floor & Pair & Layout & Sep).
assert(H0:heap_ptr_at tailfin hp0)by(unfold heap_ptr_at in *;now rewrite Heap).
exists hp0,outer,sources;split;[exact(HeapB hp0 H0)|]. split;[exact Wb|split;[exact(Space hp0 H0)|]]. split;[contradiction|]. split;[intros r I B;exact(conj(GoodRows r I B)(proj1(Sep r I B)))|]. split;[exact Floor|split;[exact Pair|]].
exact(publish_source_seed live tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 outer sources
Tables Layout Mem Dom Byte Directory Rows H0 Floor
(fun r I B=>conj(proj1(Sep r I B))(proj1(proj2(Sep r I B))))
Len Msg Buf Db Bb Keep Keys Cat Zero (proj1 W)(proj2 W) Frame).
Qed.

Theorem driver_source_seed {F}(tailfin before b:state 64 F)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address:
let P:=fun t=>floored_live t bs pl rows n bo arr tx livefloor log kbuf address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin) ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
runtime_tables_owning tailfin bs tx msg fence first owns ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
runtime_catalog_before before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
gas_cell before dir 24=Word(n2w 0) ->
message_warm_order tailfin msg ->
state_frame b=state_frame before ->
exists hp0 outer sources,heap_ptr_at b hp0 /\message_warm_order b msg /\w2n msg+176<=w2n fence+(w2n hp0-w2n fence) /\
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
storage_iterator_directory b tx hp0 outer sources /\
storage_iterator_rows b hp0 sources(first_beacon_physical_regions before dir buf packet) /\
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence (w2n hp0-w2n fence) (storage_iterator_segments sources).
Proof.
intros P Ret owns bytes Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame.
pose(Good:=fun _:table_instance=>True).
assert(Lift:forall x,P x ->selected_live bs pl rows n bo arr tx livefloor log kbuf address
(BuilderKeyBuffer buf) msg fence first Good x (w2n packet+96)).
{ intros x (prior & (rn & L & R) & Fl);exists L;split;[exists prior;split;[exists rn;exact R|exact Fl]|intros;exact I]. }
destruct(selected_driver_source_seed tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address Good
ltac:(destruct Ret as[Empty|[At|(ep & fin & M & V & Run & E)]];[now left|right;left;exact(Lift _ At)|right;right;exists ep,fin;exact(conj M(conj(Lift _ V)(conj Run E)))])
Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame)
as(h & outer & src & A & B & C & D & _ & Rest).
exists h,outer,src;exact(conj A(conj B(conj C(conj D Rest)))).
Qed.
End QcWU.

Module QQC.
Import Qbi4 Qim.
Import QbnP Ql2 Qq9 QZ Qh1.
Import QbgR QZh.
Import Qai0 Qd0 QU.
Import QBL QMw QkC.
Import QpS.
Import QU8.
Import Qap1 QXf Q1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qat8 QaIS Qatv QaH Qaw QY Qas Qbn QU QbB Qh8 QjU QbZ Qfe QyC Qaf Qa7 QdL QgO Qaj QZ Q0M QatR Qbh QNN QJ.
Import alignment.
Import QaG9 QrB Qep Q1U QaIR QOr QaFr QaDN Qrx Qd0 Qcc Qap Qai QaY Qej.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import QaHa QaJB.
Import panLang.
Import QaSK QPC Qcu QfP Qah QKD QrB QNN Qbj QaJ QlX Qdu Qbe Qbw QaS Qa2 QaM.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import QwB QGi.
Import Qui QIz QbI QaH Qar Qam Qad Qfy.

Import QaUR QaVD Qa51 Qtd QvG QpS Q1U QaQ Qhz.

 

Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
Import list.
Import pan_commonProps.
Import Qaz QbX Qb4 Qd1 Qap.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import QT QU Qb4 QaE Qfx Qdh QQ Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.
Import Qbh Qa2 Qb8 Qcr QaS QaX.
Import Qbb Q82 Qej Qql Qah.
Import Qh1 Qrx QVH.
Import Qbn Qaw ProtectedGlobal Qab QZ QCc QauE QhT.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qaff Q7J Qh2 QdL Q1U Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Import Qrt Qa4r.
Import QaKc.
Import QbwY Qtd Qamk QaVC QaQ Qhz.

Import QBq QbSK Qco0 QbEu QaPg Qok Qaz.
Import QbAH Qth QrB.
Import Qsg QqS Qpm.


Import Quk Qco1 Q2o Qup QFL Qa3 Qbe QbL Qar QY.
 
Lemma source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/ X b n) ->
named_storage_index_span s dir buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
(forall p k,X p k ->w2n fence<=w2n p) ->
builder_storage_peer_facts s bs bo buf X.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Span Before Hi Above hp r ix Ptr (_ & (_ & Slot) & _ & _ & _ & Ready & _) Name Width Live.
assert(h=hp)by(unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(row_binding_member s bs _ os account_index_table Block ltac:(apply List.in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq & Apart).
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(r=q)by(apply(reusable_address_unique s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold segment_apart;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold segment_apart;lia.
Qed.

 
Import Qavh Qco2 Qavg.
Import QoW QaoJ.
Theorem builder_step_sources input ctxt s0 k out(sys:state 64 HostMemory.HostMemory) en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib (wanted:word 64->Prop)(seed:word 64->N->Prop) hp0 outer sources (len0:N):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\index_message_separation u msg) /\scan_table_descriptor_words x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
reached system_incorporate_call en builder_incorporation_call b ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)builder_key=Some(ValWord buf) ->FLOOKUP(globals b)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation b msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock final ->
storage_index_protected b bs tx buf arr ->rows_at_base b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_call en ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->w2n bs+80<=w2n(block_key_address bs) ->w2n bo+72<=floor ->
block_outer_empty b bs ->storage_iterator_directory b tx hp0 outer sources ->storage_iterator_rows b hp0 sources seed ->
(forall p k,storage_iterator_segments sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
message_warm_order b msg ->w2n msg+176<=w2n fence+len0 ->
source_carry b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 (storage_iterator_segments sources) ->
account_ceiling b fence ->(forall hp,heap_ptr_at b hp ->w2n hp<=w2n fence+len0) ->
((exists v,registered_storage_table sources v) ->
wanted (pl+n2w 48)%w /\
initial_scan_cache b bs pl tx msg fence first seed /\
forall mid,reached builder_incorporation_call b storage_outer_tail mid ->
let Loop:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\storage_index_protected u bs tx buf arr) /\index_message_separation u msg) /\index_scan_observations b u tx wanted /\storage_outer_snapshot mid u tx in
(forall s X,reached storage_outer_tail mid(function_body guestFn_idx_start_storage)s ->Done s ->scan_headers s msg ->Loop X s ->account_scan_workspace s bs tx buf arr msg owns X ->scan_payload mid s bs pl msg X ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->scan_payload mid t bs pl msg (read_mark_regions s t X))) ->
evaluate(builder_incorporation_call,b)=(None,final) ->
(exists Z,indexed_storage_loop_state final bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
storage_iterator_rows final hp0 sources Z /\storage_iterator_directory final tx hp0 outer sources /\
account_scan_workspace final bs tx buf arr msg owns Z /\stable_source_rows final bs tx sources /\
builder_storage_peer_facts final bs bo buf(storage_iterator_segments sources)) /\
builder_rows_carry b bs bo arr tx buf lo final /\(forall a,contained_word tx 72 a ->memory final a=memory b a) /\index_scan_observations b final tx wanted.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Emp Dir0 Rows0 Inside Warm Fit Seed Ceiling Limit0 Sites0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
set(Need:=fun a=>wanted a \/ (lo<=w2n a /\scan_input_words pl bs a)).
assert(Sp:104<=lo)by(unfold lo;change(w2n sponge_frontier)with 2701132496;lia).
assert(RangeN:forall a,Need a ->104<=w2n a /\w2n a+8<=floor).
{ intros a [W|(L0 & _ & E)];[exact(Range a W)|lia]. }
assert(SelN:forall a,Need a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a).
{ intros a [W|(L0 & _ & E)];[exact(Selected a W)|left;lia]. }
assert(WordsN:forall a,Need a ->index_scan_word owns lo bs arr buf a).
{ intros a [W|(L0 & E)];[exact(Words a W)|].
exact(scan_input_word_owned bs pl rows n bo arr tx log buf fence first packet stop lo a ltac:(lia) L0 ltac:(lia) E). }
destruct(carry_cache_arrays b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 seed (storage_iterator_segments sources)
(exists v,registered_storage_table sources v) Seed Ceiling Limit0 (fun U0=>proj1(proj2(Sites0 U0))))as(Extra & Joined & InsideEx & Bind).
set(AllParts:=fun p k=>storage_iterator_segments sources p k \/ Extra p k).
assert(AllInside:forall p k,AllParts p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0).
{ intros p k0 [J|J];[exact(Inside p k0 J)|exact(InsideEx p k0 J)]. }
destruct(handoff_sources input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib Need seed len0 AllParts
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend RangeN SelN Msg Init KB Nib L F I Before Hi Align Stable WordsN U P Cut Cb Rb BoArr88 ArrBuf ArrFloor AllInside Warm Fit Joined Run)
as(mid & TailS & (((Facts & Sep) & Dsc & KeepN) & _ & WarmMid & Src & SnapMid & Em & CarryMid & TxMid) & Empty & LastS).
pose proof(fun a (W:wanted a)=>KeepN a (or_introl W))as Keep.
destruct LastS as(endTail & returnTail & Eval & Exit & Clock).
destruct Facts as(Y & Ext & (RegisteredMid & NamedSpan & SepMid & ReadMid & CoverMid) & WorkMid).
assert(HeadFloor:storage_index_header_floor mid bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(NamedSpan hp ix Pt Named Rd (table_address ix)88(or_introl(conj eq_refl eq_refl))));lia. }
destruct Src as(Slab & RtAll & KeepAll & Kai).
pose proof(runtime_subset mid bs tx msg fence first (fun p k=>owns p k \/storage_iterator_segments sources p k) _ RtAll
ltac:(intros p k0 [J|J];[now left|right;now left]))as Rt.
assert(Kept:owns_kept(storage_iterator_segments sources)b mid)by(intros p k0 a J;exact(KeepAll p k0 a(or_introl J))).
pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsMid & _).
pose proof(storage_iterator_directory_snapshot b mid tx hp0 outer sources Dir0 SnapMid TsMid)as Directory.
pose proof(storage_iterator_rows_extend b mid hp0 sources seed Y Rows0 (proj1 SnapMid) (proj1(proj2 SnapMid)) Ext Kept)as InitialRows.
pose proof(source_peers mid bs tx msg fence first bo buf dir owns (storage_iterator_segments sources) Rt NamedSpan Before Hi
(fun p l S=>proj1(Inside p l S)))as GeometryMid.
assert(K88:88<=w2n(block_key_address bs))by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;lia).
pose proof(reached_trans _ _ _ _ _ _ SiteS(reached_trans _ _ _ _ _ _ Build TailS))as ToMid.
pose proof(stable_source_seed mid bs tx msg fence first owns sources Rt (Em Emp))as St.
assert(End:exists u Z,state_frame final=state_frame u /\
indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
account_scan_workspace u bs tx buf arr msg owns Z /\storage_iterator_rows u hp0 sources Z /\
builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\stable_source_rows u bs tx sources /\
builder_rows_carry b bs bo arr tx buf lo u /\(forall a,contained_word tx 72 a ->memory u a=memory b a) /\
index_scan_observations b u tx wanted /\storage_outer_snapshot mid u tx).
{ destruct(classic(exists v,registered_storage_table sources v))as[Used|NoneUsed].
2:{ destruct Directory as(Ts & Slot & Ready & Term).
destruct(indexed_item_values mid hp0 outer sources (proj1 Ready)
(indexed_values_of_terminals mid hp0 outer sources Ready Term))as(count & order & nodes & Count & _ & _ & Items).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite <-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i & v & _ & _ & V).
exfalso;apply NoneUsed;exists v;exact V. }
subst count.
assert(Short:withdrawal_empty_outer mid).
{ exists tx,(table_address outer);exact(conj Ts(conj Slot(proj2 Count))). }
exists mid,Y;exact(conj(Empty Short)(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))
(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj CarryMid(conj TxMid(conj(conj Dsc Keep)(storage_outer_snapshot_start mid tx)))))))))). }
pose proof(Sites0 Used)as(WantedPl & (Lpl & _) & SiteMid).
pose proof(SiteMid mid TailS)as Sites.
destruct(Bind Used)as(ws0 & item & W0 & Data & EqExtra).
assert(CacheMid:scan_payload mid mid bs pl msg seed).
{ refine(scan_arrays_after_accounts b mid bs pl tx msg seed ws0 item (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root (reached_trans _ _ _ _ _ _ Sys Build)))
TailS Lpl W0 Data (proj1 SnapMid)(proj1(proj2 SnapMid))(conj Dsc _) _).
2:{ intros p k0 a J;apply(KeepAll p k0 a);right;now rewrite EqExtra. }
pose proof(proj1(Words _ WantedPl))as Limit.
rewrite frame_slot_offset in Limit by(pose proof(w2n_lt bs);lia).
intros a W;apply KeepN;right;split;[destruct W;lia|exact W]. }
assert(HdrMid:message_warm_order mid msg ->scan_headers mid msg).
{ destruct Rt as(hM & oM & fM & wM & _ & _ & _ & _ & TX & FM & _).
exact(scan_headers_at_mid mid msg dir buf NamedSpan ltac:(lia)). }
assert(AtEnd:=initialized_stable_tail input ctxt s0 k sys mid endTail b b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo returnTail lower hp0 outer sources lo D SysR ToMid U P BufKey
(conj(conj(ex_intro _ Y(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj HdrMid(conj(scan_payload_extend mid mid bs pl msg seed Y CacheMid Ext)(conj CarryMid TxMid)))))))))Sep)(conj(conj Dsc Keep)(storage_outer_snapshot_start mid tx)))
ltac:(lia) ArrFloor ltac:(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in *;unfold lo in L;lia) ltac:(unfold lo in L;lia) ltac:(lia) BoFloor BOend Before Hi Align Words Directory K88 BO BoArr88 ArrBuf BsKey
(fun s0' X0 Here Live Ts Work Payload=>Sites s0' X0 Here ltac:(destruct Live as(((X1 & T1 & W1 & R1 & G1 & _ & _ & _ & ((P1 & _) & _)) & S1) & O1 & N1);exact(conj(conj(ex_intro _ X1(conj T1(conj W1(conj R1(conj G1 P1)))))S1)(conj O1 N1))) ltac:(destruct Live as(((x1 & _ & _ & _ & _ & _ & HM & _) & _) & _);exact(HM WarmMid)) Ts Work Payload)
Eval ltac:(lia)).
destruct AtEnd as(((Z & Post & Work & RowsDone & GeoDone & StableDone & _ & _ & (CarryDone & TxDone)) & StableZ) & Obs & Snap).
exists endTail,Z;exact(conj Exit(conj Post(conj Work(conj RowsDone(conj GeoDone(conj StableDone(conj CarryDone(conj TxDone(conj Obs Snap))))))))). }
clear Exit Eval Clock endTail.
destruct End as(endTail & Z & Exit & Post & Work & RowsDone & GeoDone & StableDone & CarryDone & TxDone & Obs & Snap).
pose proof(indexed_storage_loop_frame endTail final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z Exit Post)as LF.
pose proof(proj1(registered_scan_with_tables final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LF)))as(hN & osN & fsN & wsN & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsN & _).
pose proof(storage_outer_snapshot_frame mid endTail final tx Exit Snap)as SnapN.
split;[exists Z;split;[exact LF|split;[exact(storage_iterator_rows_frame endTail final hp0 sources Z Exit RowsDone)|split;[exact(storage_iterator_directory_snapshot mid final tx hp0 outer sources Directory SnapN TsN)|exact(conj(account_workspace_frame endTail final bs tx buf arr msg owns Z Exit Work)(conj(stable_source_frame endTail final bs tx sources Exit StableDone)(builder_storage_peer_frame endTail final bs bo buf _ Exit GeoDone)))]]]|split].
- destruct CarryDone as(P1 & R1 & W1 & B1);split;[exact(storage_index_protected_frame endTail final bs tx buf arr Exit P1)|split;[exact(represented_rows_frame endTail final bs _ Exit R1)|split]].
+ intros y G Ly Ky;rewrite<-(W1 y G Ly Ky);exact(f_equal(fun z=>memory z y)Exit).
+ intros off FitOff;rewrite<-(B1 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)Exit).
- split;[|exact(scan_observations_trans b endTail final tx wanted Obs(scan_observations_same_frame endTail final tx wanted Exit))].
intros a Ca;rewrite<-(TxDone a Ca);exact(f_equal(fun z=>memory z a)Exit).
Qed.
End QQC.

Module QaMI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import list.
Import Qar QaH Qpm QoW Qaeu QGQ Qam.
Open Scope N_scope.

 
Lemma source_representatives sources:
exists xs:list table_instance,List.NoDup(map table_address xs) /\
(forall r,List.In r xs ->List.In r sources /\table_bytes r=32) /\
forall v,registered_storage_table sources v ->inner_member xs v.
Proof.
induction sources as[|r rs (xs & ND & Sub & Cover)].
- exists nil;split;[constructor|split;[intros r I;contradiction|intros v(q & I & _);contradiction]].
- destruct(classic(table_bytes r=32 /\~List.In(table_address r)(map table_address xs)))as[(W & NotIn)|Skip].
+ exists(r::xs);split;[constructor;assumption|split].
* intros q [<-|I];[split;[now left|exact W]|destruct(Sub q I);split;auto;now right].
* intros v(q & [<-|I] & E & B).
-- exists r;split;[now left|auto].
-- destruct(Cover v(ex_intro _ q(conj I(conj E B))))as(p & P & G).
exists p;split;[now right|exact G].
+ exists xs;split;[exact ND|split].
* intros q I;destruct(Sub q I);split;auto;now right.
* intros v(q & [<-|I] & E & B).
-- assert(InX:List.In(table_address r)(map table_address xs))by(apply NNPP;auto).
apply in_map_iff in InX as(p & Ep & Ip).
exists p;split;[exact Ip|split;[now rewrite Ep|exact(proj2(Sub p Ip))]].
-- apply Cover;exists q;auto.
Qed.

Lemma merge_source_group {F}(s:state 64 F)hp owns rows sources:
reusable_instance_group s hp (fun b n=>owns b n \/storage_iterator_segments sources b n) rows ->
List.NoDup(map table_address rows) ->
(forall r,List.In r sources ->table_bytes r=32 ->reusable_instance_ready s hp r /\apart_from owns r) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
exists xs,reusable_instance_group s hp owns(rows++xs) /\List.NoDup(map table_address(rows++xs)) /\
(forall r,List.In r xs ->List.In r sources /\table_bytes r=32) /\
forall v,registered_storage_table sources v ->inner_member xs v.
Proof.
intros (Ready & Peer) ND Good Pair.
destruct(source_representatives sources)as(xs & NX & Sub & Cover).
assert(Cross:forall r q,List.In r rows ->List.In q xs ->apart_from(instance_segments q)r).
{ intros r q I J b n c k S T;refine(proj2(Ready r I)b n c k _ T).
right;exists q;exact(conj(proj1(Sub q J))(conj(proj2(Sub q J))S)). }
exists xs;split;[split|split;[|exact(conj Sub Cover)]].
- intros r I;apply in_app_or in I as[A|B].
+ split;[exact(proj1(Ready r A))|intros b n c k S;apply(proj2(Ready r A)b n c k(or_introl S))].
+ exact(Good r(proj1(Sub r B))(proj2(Sub r B))).
- intros r q I J E;apply in_app_or in I as[A|B];apply in_app_or in J as[C|D].
+ exact(Peer r q A C E).
+ exact(Cross r q A D).
+ exact(apart_sym _ _(Cross q r C B)).
+ exact(Pair q r(proj1(Sub q D))(proj1(Sub r B))(fun H=>E(eq_sym H))).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr I J;apply in_map_iff in I as(r & Er & Ir);apply in_map_iff in J as(q & Eq & Iq).
pose proof(Cross r q Ir Iq(table_address q)88(table_address r)88
(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold segment_apart in Dis;rewrite Er,Eq in Dis;lia.
Qed.
End QaMI.

Module QbYh.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Import QqE Qgo QHG QKa QfO Qaz.

 
Lemma fresh_rows_apart_gap {F}(t:state 64 F)bs tx arr hp fresh:
transaction_fields_after_record t tx ->List.Forall2(represents_block_row t tx)tx_rows fresh ->
(forall r,List.In r fresh ->reusable_instance_ready t hp r) ->
w2n(block_key_address bs)<=w2n arr+128 ->w2n arr+128<=w2n tx ->
forall q,List.In q fresh ->apart_from(merge_gap bs arr)q.
Proof.
intros Floor Tr Rd KeyArr ArrTx q Iq b n c k(-> & ->)Seg.
destruct(forall2_in_right _ _ _ q Tr Iq)as(spec & Ispec & ((_ & Slot) & _)).
pose proof(Floor spec(table_address q)Ispec Slot)as Above.
pose proof(reusable_segment_above_address t hp q c k(Rd q Iq)Seg)as Up.
left;unfold receipt_region_size;lia.
Qed.
End QbYh.

Module QIp.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Import QqE Qgo QHG QKa QfO Qaz.

Import QaMI Qaeu QoW Qpm QbYh Qok.

Lemma source_forall2_left {A B}(R:A->B->Prop)xs ys:
List.Forall2 R xs ys ->forall a,List.In a xs ->exists b,List.In b ys /\R a b.
Proof.
intros P;induction P;intros a I;[contradiction|].
destruct I as[<-|I];[exists y;split;[now left|assumption]|].
destruct(IHP a I)as(b & J & K);exists b;split;[now right|exact K].
Qed.

 
Theorem merge_source_top_apart {F}(s:state 64 F)hp (owns:word 64->N->Prop) bs tx arr old fresh sources:
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
(forall r,List.In r old ->instance_ready s hp r) ->
reusable_instance_group s hp (fun b n=>owns b n \/storage_iterator_segments sources b n)(old++fresh) ->
List.NoDup(map table_address(old++fresh)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
owns bs 80 ->owns tx 72 ->rows_at_base s bs arr ->transaction_fields_after_record s tx ->
(forall r,List.In r sources ->table_bytes r=32 ->reusable_instance_ready s hp r /\w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall r,List.In r sources ->table_bytes r=32 ->apart_from owns r) ->
exists others,top_state s hp owns bs tx arr old others /\
forall v,registered_storage_table sources v ->inner_member others v.
Proof.
intros H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair Away.
assert(Good:forall r,List.In r sources ->table_bytes r=32 ->reusable_instance_ready s hp r /\apart_from owns r).
{ intros r I W;exact(conj(proj1(Src r I W))(Away r I W)). }
destruct(merge_source_group s hp owns (old++fresh) sources Group ND Good Pair)
as(xs & All & Unique & Sub & Cover).
exists(fresh++xs);split.
2:{ intros v V;destruct(Cover v V)as(q & J & Rest);exists q;split;[apply in_or_app;now right|exact Rest]. }
unfold top_state;rewrite !app_assoc.
split;[exact H|split;[exact A|split;[exact Max|split;[exact Bs|split;[exact Ts|split;[exact Old|split]]]]]].
- intros spec I;destruct(source_forall2_left _ _ _ Fresh spec I)as(q & J & Rq).
exists q;split;[apply in_or_app;now left|exact Rq].
- split;[exact R|split;[exact All|split;[exact Unique|split]]].
+ intros q I;apply in_app_or in I as[J|X].
* apply in_app_or in J as[O|N].
-- intros b n c k (-> & ->) S;exact(Rows hp old Old R q O c k S).
-- exact(fresh_rows_apart_gap s bs tx arr hp fresh Fields Fresh
(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))) ltac:(lia) T q N).
* destruct(Sub q X)as(I & W);destruct(Src q I W)as(Ready & Floor).
intros b n c k (-> & ->) S;pose proof(reusable_segment_above_address s hp q c k Ready S).
left;unfold receipt_region_size;lia.
+ destruct(Bounds tx 72 OT)as(_ & _ & End). split;[exact Bounds|split;[exact K|split;[exact L|split;[lia|exact(conj OB OT)]]]].
Qed.

Theorem merge_source_top {F}(s:state 64 F)hp (owns:word 64->N->Prop) bs tx arr old fresh sources:
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
(forall r,List.In r old ->instance_ready s hp r) ->
reusable_instance_group s hp (fun b n=>owns b n \/storage_iterator_segments sources b n)(old++fresh) ->
List.NoDup(map table_address(old++fresh)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
owns bs 80 ->owns tx 72 ->rows_at_base s bs arr ->transaction_fields_after_record s tx ->
(forall r,List.In r sources ->table_bytes r=32 ->reusable_instance_ready s hp r /\w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall b n,owns b n ->w2n b+n<=w2n tx+72) ->
exists others,top_state s hp owns bs tx arr old others /\
forall v,registered_storage_table sources v ->inner_member others v.
Proof.
intros H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair Low.
refine(merge_source_top_apart s hp owns bs tx arr old fresh sources H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair _).
intros r I W b n c k Owned Seg;specialize(Low b n Owned).
destruct(Src r I W)as(Ready & Floor).
pose proof(reusable_segment_above_address s hp r c k Ready Seg);left;lia.
Qed.
End QIp.

Module QbEv.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QqE Qbgy Qa61 QaXC Qaeu QatS.
Import QakT Qaj6 QUH QO1 Qqv Qq5 QeX Qbp Qanh Qajr QCE.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Q9o QaXD Qj4 Qlz QbH.

Import Qbc0.
Import QaoJ Qac8 QoW Qdt QdA QacP.

 
Lemma empty_block_registry {F}(s:state 64 F)hp r bits(P:word 64->Prop):
instance_ready s hp r ->root_known_empty s(table_address r) ->
owned_terminal_table s(table_address r)bits P /\linked_or_empty s r.
Proof.
intros(_ & _ & _ & Cont)Empty;split;[|left;exact Empty].
destruct Cont as(_ & _ & _ & _ & _ & [(Lay & Hd & _)|(pos & next & RR & Nx & _)]).
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _).
destruct(Hd 64(n2w 1)(or_intror(or_introl eq_refl)))as(D & G).
exists(array_nodes(table_arrays_at r)),(n2w 1);split;[exact Ns|split;[exact(conj D G)|]].
intros i v L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- exfalso;destruct RR as(_ & root & live & tag & Index & Live).
destruct Index as((_ & _ & _ & _ & _ & _ & (_ & Root) & Tree & _) & _).
pose proof(Live root(proj1(proj2 Tree)))as(Pos & _).
unfold root_known_empty in Empty;rewrite Root in Empty;injection Empty as E;subst root.
change(w2n(n2w 0:word 64))with 0 in Pos;lia.
Qed.

Theorem merge_registry_from_facts {F}(initial x y z:state 64 F) h owns bs ts arr old others Src bw ow ret:
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
reached(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state y h owns bs ts arr old others ->seed_facts y h old others Src bs ts bw ow ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->
exists h' old' others' Src' bw' ow',top_state z h' owns bs ts arr old' others' /\gas_cell z bs 32=panSem.Word bw' /\
owned_terminal_table z bw'(n2w 20*n2w 8)%w(fun v=>resident_member z h' others' v /\~Src' v /\v<>ow') /\
(forall r,List.In r old' ->table_address r=bw' ->linked_or_empty z r).
Proof.
intros M At Ry Ty(Cb & Co & SrcP & Own & Iv & Lnk) Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cx.
destruct storage_declarations as(_ & Eo & Eb).
destruct(storage_loop_located _ x y z(typed_frame_inv owns bs ts arr)ret Cx Ry)
as(o & b & w & Fw & h' & o' & ot & Src' & bw' & ow' & Tw & _ & Cbw & _ & _ & _ & Ownw & _ & Lnkw);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite <-Eo;exact Ro))as(ow2 & ->).
destruct(load_word y _ b ltac:(rewrite <-Eb;exact Rb))as(bw2 & ->).
pose proof Ty as(_ & _ & _ & Gb & Gt & _).
pose proof(state_cell_value y _ bs bw2 Gb ltac:(rewrite <-Eb;exact Rb))as Cb2.
pose proof(state_cell_value y _ ts ow2 Gt ltac:(rewrite <-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as <-;rewrite Co in Co2;injection Co2 as <-.
split.
+ exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+ intros s t r Rs Lo Lb E N Inv.
refine(typed_iteration_to_lookup _ x owns bs ts arr _ _ Cx _ s t r Rs Lo Lb E N Inv).
intros u v r' flag key src Ru.
exact(lookup_arm initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru)).
- destruct(frame_memory w z Fw)as(Dz & Mz).
assert(Bz:be z=be w)by exact(eq_sym(f_equal(@be 64 F)Fw)).
pose proof Tw as(_ & _ & _ & _ & _ & _ & _ & ReadyW & _).
exists h',o',ot,Src',bw',ow';split;[exact(top_state_same_frame w z h' owns bs ts arr o' ot Fw Tw)|split].
{ unfold gas_cell;rewrite Mz;exact Cbw. }
split.
{ apply(owned_mono z _ _(fun v=>resident_member w h' ot v /\~Src' v /\v<>ow'));[|exact(owned_same w z _ _ _ Dz Mz Ownw)].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;exact(conj Iq(conj Aq(conj Bq(ready_frame w z h' q(eq_sym Fw)Rq)))). }
intros r Ir Ar;apply(linked_segment_frame w z h' r(ReadyW r Ir)(Lnkw r Ir Ar)Dz Bz).
intros c n a _ _;exact(Mz a).
Qed.

Theorem merge_registry_entry {F}(initial x y:state 64 F) hp owns bs ts arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->seed_facts x hp old others Src bs ts bw ow ->
forall z ret,evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->
exists h' old' others' Src' bw' ow',top_state z h' owns bs ts arr old' others' /\gas_cell z bs 32=panSem.Word bw' /\
owned_terminal_table z bw'(n2w 20*n2w 8)%w(fun v=>resident_member z h' others' v /\~Src' v /\v<>ow') /\
(forall r,List.In r old' ->table_address r=bw' ->linked_or_empty z r).
Proof.
intros M At Route T0 F0 z ret Run.
pose proof At as At0;pose proof(route_reaches _ _ _ _ _ Route)as Ry.
rewrite installed_union_order in At,Route;cbn[fold_right direct_union_order]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(union_entry initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(seed_union_step initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32) Src bw ow
M A1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T0 F0 R1)as(h1 & o1 & L1 & T1 & F1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(union_entry initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(seed_union_step initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32) Src bw ow
M A2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T1 F1 R2)as(h2 & o2 & L2 & T2 & F2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(union_entry initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(seed_union_step initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8) Src bw ow
M A3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T2 F2 R3)as(h3 & o3 & L3 & T3 & F3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(union_entry initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(seed_union_step initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32) Src bw ow
M A4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T3 F3 R4)as(h4 & o4 & L4 & T4 & F4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(union_entry initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(seed_union_step initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8) Src bw ow
M A5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T4 F4 R5)as(h5 & o5 & L5 & T5 & F5).
exact(merge_registry_from_facts initial x u5 z h5 owns bs ts arr o5 others Src bw ow ret M At0 Ry T5 F5 Run).
Qed.

 
End QbEv.

Module QbYi.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Import QqE Qgo QHG QKa QfO Qaz.

Import QaMI Qaeu QoW Qpm QbYh Qok.

Import QIp QaoJ QbEv QqS QarL Qcg.

 
Theorem merge_directory_seed {F}(s:state 64 F)hp owns bs tx arr old others hp0 outer sources:
top_state s hp owns bs tx arr old others ->
storage_iterator_directory s tx hp0 outer sources ->
(forall v,registered_storage_table sources v ->inner_member others v) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
exists bw,seed_facts s hp old others(registered_storage_table sources)bs tx bw(table_address outer).
Proof.
intros (_ & _ & _ & _ & _ & Old & Fresh & Ready & _ & ND & _)
(_ & (_ & Slot) & R & Terminals) Members Empty.
destruct(source_forall2_left _ _ _ Old (Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & InB & (_ & B) & _).
change(gas_cell s bs 32=panSem.Word(table_address br))in B.
destruct(Fresh (Build_record_table 32 20 24 8) ltac:(cbn;tauto))as(tr & InT & (_ & T) & Width & _).
change(gas_cell s tx 32=panSem.Word(table_address tr))in T.
change(table_bytes tr=20)in Width.
rewrite Slot in T;injection T as E.
exists(table_address br);split;[exact B|split;[exact Slot|split]].
- intros v V;pose proof(Members v V)as M;split;[exact M|].
destruct M as(q & I & Addr & W);intro Eq.
assert(Same:q=tr)by(exact(nodup_same_member _ q tr ND (in_or_app _ _ _(or_intror I))
(in_or_app _ _ _(or_intror InT))(eq_trans Addr(eq_trans Eq E)))).
subst q;lia.
- split.
+ exact(proj1(empty_block_registry s hp br _ _ (Ready br InB)(Empty _ B))).
+ split.
* exact(indexed_item_values s hp0 outer sources (proj1 R)
(indexed_values_of_terminals s hp0 outer sources R Terminals)).
* intros r I Eq;left;rewrite Eq;exact(Empty _ B).
Qed.
End QbYi.

Module QbwZ.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf QJ Qbo QbK QaG QaV QmA QbZ QbB Qaa.

Import Qac Qdj.
Import QqE Qnm Qa0 Qaq Qau.

Lemma merge_run_route {F}(x z:state 64 F)ret:
evaluate(function_body guestFn_merge_tx_into_block,x)=(Some(panSem.Return ret),z) ->
exists y,follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y /\
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z).
Proof.
rewrite installed_union_order;cbn[fold_right direct_union_order];intro Run.
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (direct_union 24) eq_refl) Run)as(u1 & U1 & R1).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (direct_union 8) eq_refl) R1)as(u2 & U2 & R2).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (direct_union 40) eq_refl) R2)as(u3 & U3 & R3).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (direct_union 16) eq_refl) R3)as(u4 & U4 & R4).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (direct_union 48) eq_refl) R4)as(u5 & U5 & R5).
exists u5;split;[|exact R5].
cbn[five_unions follows_route].
eexists;exists u1;split;[reflexivity|split;[apply seq_right_run;exact U1|]].
eexists;exists u2;split;[reflexivity|split;[apply seq_right_run;exact U2|]].
eexists;exists u3;split;[reflexivity|split;[apply seq_right_run;exact U3|]].
eexists;exists u4;split;[reflexivity|split;[apply seq_right_run;exact U4|]].
eexists;exists u5;split;[reflexivity|split;[apply seq_right_run;exact U5|split;reflexivity]].
Qed.
End QbwZ.

Module QbSM.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Import QqE Qh1.

 
Lemma top_add_gap {F}(s:state 64 F)hp owns bs tx arr old others:
top_state s hp owns bs tx arr old others ->
top_state s hp (fun b k=>owns b k \/merge_gap bs arr b k) bs tx arr old others.
Proof.
intros(H & A & Max & B & T & O & R & Strong & (G & Peer) & ND & Apart & Bounds & L & K & U & Bs & Tx).
split;[exact H|split;[exact A|split;[exact Max|split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact Strong|split]]]]]]]].
- split;[|exact Peer];intros r I;split;[exact(proj1(G r I))|].
intros b n c k [Owned|Gap];[exact(proj2(G r I)b n c k Owned)|exact(Apart r I b n c k Gap)].
- split;[exact ND|split;[exact Apart|split]].
+ intros b n [Owned|(-> & ->)];[exact(Bounds b n Owned)|unfold receipt_region_size;lia].
+ exact(conj L(conj K(conj U(conj(or_introl Bs)(or_introl Tx))))).
Qed.

Import QaoJ.
Theorem top_union_words {F}(initial s t:state 64 F) hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached QG.entry_call initial(direct_union off)s ->
List.In bspec(block_rows++[account_index_table]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
top_state s hp owns bs ts arr old others ->evaluate(direct_union off,s)=(None,t) ->
owns_kept owns s t.
Proof.
intros M At Ib Ob It Ot Wd Top Run.
destruct(top_union_step_frame initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd Top Run)
as(h & pre & dst & post & a & _ & _ & _ & _ & Keep & _).
intros b n x O C;exact(Keep b n x(or_introl O)C).
Qed.

Theorem top_unions_words {F}(initial x y:state 64 F) hp owns bs ts arr old others:
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->
owns_kept owns x y.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right direct_union_order]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(union_entry initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
pose proof(top_union_words initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)
M A1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T0 R1)as K1.
destruct(top_union_step initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)
M A1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T0 R1)as(h1 & o1 & L1 & T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(union_entry initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
pose proof(top_union_words initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)
M A2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T1 R2)as K2.
destruct(top_union_step initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)
M A2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T1 R2)as(h2 & o2 & L2 & T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(union_entry initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
pose proof(top_union_words initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)
M A3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T2 R3)as K3.
destruct(top_union_step initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)
M A3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T2 R3)as(h3 & o3 & L3 & T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(union_entry initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
pose proof(top_union_words initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)
M A4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T3 R4)as K4.
destruct(top_union_step initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)
M A4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T3 R4)as(h4 & o4 & L4 & T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(union_entry initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
pose proof(top_union_words initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)
M A5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T4 R5)as K5.
destruct(top_union_step initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)
M A5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl T4 R5)as(h5 & o5 & L5 & T5).
intros b n a O Cw;rewrite(K5 b n a O Cw),(K4 b n a O Cw),(K3 b n a O Cw),(K2 b n a O Cw);exact(K1 b n a O Cw).
Qed.
End QbSM.

Module QbIV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qajr QagT Qbw Qa2 Qbj QaX Qar QaH Qbh Qeh Qbx QaD Qae QT QU QQ QN Qga Q7l Qac QaJ Qan QaS QJ Qam QZ Qad Qaf Qaa.

Import Qanh QVt Qvq Qdj Qg9.
Import Qat6 Qaj6 QaeD.
Import QUH QOl QuV.
Import QqW Qq5 Qa7 QgO QarH.
Import Permutation.
Import QarI QakT Qdt QdA.
Import Qac8 Qal0 Qeh QcF QY.
Import lemmas.
Import QatS Qa61 QaXC.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qj4 QkQ Qe9 QwK QcV.
Import Qlz Qau4 Qcg.
Import Qaww Qvq QakT Qaj6 QeX QdL Qce Qac Qq5 QqE.
Import Qaeu Qh1.
Theorem typed_iteration_words {F}(root:prog 64)(start:state 64 F) owns bs ts arr o b:
code start=guest_table ->
(forall u v r flag key src,reached root start get_outer_entry u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(get_outer_entry,u)=(r,v) ->normal_control r ->
typed_arm_inv owns bs ts arr o b key src(state_frame u) ->typed_frame_inv owns bs ts arr o b(state_frame v) /\owns_kept owns(state_frame u)(state_frame v)) ->
forall s t r,reached root start storage_body s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->
evaluate(storage_body,s)=(r,t) ->normal_control r ->
typed_frame_inv owns bs ts arr o b(state_frame s) ->typed_frame_inv owns bs ts arr o b(state_frame t) /\owns_kept owns(state_frame s)(state_frame t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(path_code _ _ C0 _ _ R)as C.
unfold merge_iteration in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(merge_item_arguments s pc ls sh C Entry)as(-> & aw & idx & Ho & Lt & Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(function_body guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(merge_item_tail,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Same:state_frame u0=state_frame en)
by exact(read_only_observation(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ QaXC.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in *.
assert(Fu:state_frame u=state_frame s)by(change(state_frame u0=state_frame s);rewrite Same;reflexivity).
assert(Ru:reached root start merge_item_tail u)
by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',state_frame z'=state_frame u ->typed_frame_inv owns bs ts arr o b(state_frame z')).
{ intros z' Fz;apply(typed_frame_closed _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(tail_cases u z r' Tail N)as[Fz|(w & r1 & z1 & G & Nz & Arm1 & N1 & Fz)];
[split;[exact(Back z Fz)|change(owns_kept owns(state_frame s)(state_frame z));rewrite Fz,Fu;unfold owns_kept;intros;reflexivity]|].
destruct Inv as(x0 & Fx & h & old & others & Src & bw & ow & Tx & Eb & Cb & Eo & Co & SrcP & Ov & Iv & Lnk).
assert(Ea:aw=ow)by(unfold has_word in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(frame_memory x0 en(eq_trans Fx eq_refl))as(Dm & Mm).
destruct(tx_outer_member x0 h owns bs ts arr old others ow Tx Co)as(q & _ & Aq & Rq).
destruct(ready_key_slots x0 h q Rq)as(keys & stride & K & S);rewrite Aq in K,S.
assert(Ien:item_values en ow Src)by exact(item_values_frame x0 en ow Src Dm Mm Iv).
destruct(item_result_key en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)
as[->|(key & src & -> & Psrc & Krow)].
- exfalso;apply Nz;cbn[merge_item_guard eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as <-;reflexivity.
- assert(Rg:reached root start get_outer_entry u).
{ assert(Hb:bool_decide(w=n2w 0)=false)
by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))
(branch_run _ get_outer_entry panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(typed_frame_inv owns bs ts arr o b(state_frame z) /\owns_kept owns(state_frame s)(state_frame z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |
exact QaXC.one_nonzero|exact Arm1|exact N1|].
+ cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(frame_memory en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(row_key_same en x0 _ _ Dx Mx Krow)].
Qed.
End QbIV.

Module QbqL.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QqE Qbgy Qa61 QaXC Qaeu QatS.
Import QakT Qaj6 QUH QO1 Qqv Qq5 QeX Qbp Qanh Qajr QCE.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Local Abbreviation get_body:=(function_body guestFn_htab_get).
Import Q9o QaXD Qj4 Qlz QbH.

Import Qbc0.

Import QaoJ QbSM QbIV Qh1.
Definition merge_final_top {F}(z:state 64 F) owns bs ts arr :=
exists w h old others,state_frame w=state_frame z /\top_state w h owns bs ts arr old others.

Theorem merge_words_from_facts {F}(initial x y z:state 64 F) h owns bs ts arr old others Src bw ow ret:
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
reached(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state y h owns bs ts arr old others ->seed_facts y h old others Src bs ts bw ow ->
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->rows_at_base z bs arr /\owns_kept owns y z /\merge_final_top z owns bs ts arr.
Proof.
intros M At Ry Ty(Cb & Co & SrcP & Own & Iv & Lnk) Run.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cx.
destruct storage_declarations as(_ & Eo & Eb).
destruct(storage_loop_located _ x y z(fun o b st=>typed_frame_inv owns bs ts arr o b st /\owns_kept owns y st)ret Cx Ry)
as(o & b & (w & Fw & h' & o' & ot & Src' & bw' & ow' & Tw & _) & Kept);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite <-Eo;exact Ro))as(ow2 & ->).
destruct(load_word y _ b ltac:(rewrite <-Eb;exact Rb))as(bw2 & ->).
pose proof Ty as(_ & _ & _ & Gb & Gt & _).
pose proof(state_cell_value y _ bs bw2 Gb ltac:(rewrite <-Eb;exact Rb))as Cb2.
pose proof(state_cell_value y _ ts ow2 Gt ltac:(rewrite <-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as <-;rewrite Co in Co2;injection Co2 as <-.
split.
+ split;[|unfold owns_kept;intros;reflexivity]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+ intros s t r Rs Lo Lb E N (Inv & Prior).
destruct(typed_iteration_words _ x owns bs ts arr (ValWord ow) (ValWord bw) Cx
(fun u v r' flag key src Ru=>lookup_arm_words initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru))
s t r Rs Lo Lb E N Inv)as(Next & Step).
split;[exact Next|intros p k a O C;exact(eq_trans(Step p k a O C)(Prior p k a O C))].
- split;[|split;[exact Kept|exists w,h',o',ot;exact(conj Fw Tw)]]. apply(represented_rows_frame w z bs _ (eq_sym Fw)).
exact(top_state_rows w h' owns bs ts arr o' ot Tw).
Qed.

Import QGi.
Theorem merge_words_top_entry {F}(initial x y:state 64 F) hp owns bs ts arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->seed_facts x hp old others Src bs ts bw ow ->
forall z ret,evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->rows_at_base z bs arr /\owns_kept owns x z /\
merge_final_top z owns bs ts arr /\((forall v,~Src v) ->withdrawal_empty_outer y).
Proof.
intros M At Route T0 F0 z ret Run.
pose proof(top_unions_words initial x y hp owns bs ts arr old others M At Route T0)as Early.
pose proof At as At0;pose proof(route_reaches _ _ _ _ _ Route)as Ry.
rewrite installed_union_order in At,Route;cbn[fold_right direct_union_order]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(union_entry initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(seed_union_step initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32) Src bw ow
M A1 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T0 F0 R1)as(h1 & o1 & L1 & T1 & F1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(union_entry initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(seed_union_step initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32) Src bw ow
M A2 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T1 F1 R2)as(h2 & o2 & L2 & T2 & F2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(union_entry initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(seed_union_step initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8) Src bw ow
M A3 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T2 F2 R3)as(h3 & o3 & L3 & T3 & F3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(union_entry initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(seed_union_step initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32) Src bw ow
M A4 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T3 F3 R4)as(h4 & o4 & L4 & T4 & F4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(union_entry initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(seed_union_step initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8) Src bw ow
M A5 ltac:(cbn;tauto) eq_refl ltac:(cbn;tauto) eq_refl eq_refl ltac:(lia) T4 F4 R5)as(h5 & o5 & L5 & T5 & F5).
destruct(merge_words_from_facts initial x u5 z h5 owns bs ts arr o5 others Src bw ow ret M At0 Ry T5 F5 Run)as(Rows & Late & Last).
split;[exact Rows|split;[intros p k a O C;exact(eq_trans(Late p k a O C)(Early p k a O C))|]].
split;[exact Last|].
intros NoneUsed.
destruct T5 as(_ & _ & _ & _ & Ts & _ & Fresh & _).
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn[tx_rows List.In];tauto))as(q & _ & (Dom & Ptr) & _).
destruct F5 as(_ & Slot & _ & _ & (count & order & nodes & Count & _ & _ & Items) & _).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite <-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i & v & _ & _ & V).
exfalso;exact(NoneUsed v V). }
subst count;exists ts,ow;exact(conj Ts(conj(conj Dom Slot)(proj2 Count))).
Qed.

Theorem merge_words_entry {F}(initial x y:state 64 F) hp owns bs ts arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)x ->
follows_route five_unions(function_body guestFn_merge_tx_into_block)x after_direct_unions y ->
top_state x hp owns bs ts arr old others ->seed_facts x hp old others Src bs ts bw ow ->
forall z ret,evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) ->rows_at_base z bs arr /\owns_kept owns x z /\
((forall v,~Src v) ->withdrawal_empty_outer y).
Proof.
intros M At Route T0 F0 z ret Run.
destruct(merge_words_top_entry initial x y hp owns bs ts arr old others Src bw ow M At Route T0 F0 z ret Run)as(Rows & Kept & _ & Empty).
exact(conj Rows(conj Kept Empty)).
Qed.
End QbqL.

Module QcWV.
Import QGi.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Import QqE Qgo QHG QKa QfO Qaz.

Import QaMI Qaeu QoW Qpm QbYh Qok.

Import QIp QaoJ QbEv QqS QarL Qcg.

Import QbYi QbwZ QaQ QyD Qtd Qhz Qjm Qad.

Definition merge_records (bs tx b:word 64)(n:N):=(b=bs /\n=80) \/ (b=tx /\n=72).

Import Qavh Qup QpS Qu7 Qaa2 QbL QaX.
Import QbSM QbqL Qh1.
Theorem merge_registered_rows {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp0 outer sources X:
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (indexed_storage_scan_ownership X s dir packet) ->
account_scan_workspace s bs tx buf arr msg owns X ->
stable_source_rows s bs tx sources ->
builder_storage_peer_facts s bs bo buf(storage_iterator_segments sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
rows_at_base s bs arr ->transaction_fields_after_record s tx ->
storage_iterator_directory s tx hp0 outer sources ->storage_iterator_rows s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell s bs 32=panSem.Word bw ->root_known_empty s bw) ->
evaluate(function_body guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
rows_at_base z bs arr /\owns_kept(merge_gap bs arr)s z /\
exists y,follows_route five_unions(function_body guestFn_merge_tx_into_block)s after_direct_unions y /\
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) /\(sources=nil ->withdrawal_empty_outer y).
Proof.
intros M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run.
destruct(indexed_storage_workspace_layout s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & _).
destruct Reg as((hp & old & fresh & warm & H & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Old & Fresh & _ & Group & ND & Bounds)
& top & parts & records & zones & os & fs & ix & Pt & _ & Os & _ & Gr & Strong & _).
assert(Eh:hpt=hp)by(unfold heap_ptr_at in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold heap_ptr_at in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(reusable_rows_unique s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->instance_ready s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
assert(Inc:forall b k,merge_records bs tx b k ->owns b k).
{ intros b k [(-> & ->)|(-> & ->)];assumption. }
assert(Avoid:forall r,List.In r(old++fresh) ->apart_from(storage_iterator_segments sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1 & o2 & B1 & B2 & ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(reusable_address_unique s hp hp r' row (proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(fresh_instance_is_reusable s hp row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(gas_cell s bs 72=panSem.Word(table_address r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->reusable_instance_ready s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(stable_source_match s bs tx sources hp o1 fresh St B1 Fresh R1)as Gap.
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:reusable_instance_group s hp (fun b k=>merge_records bs tx b k \/storage_iterator_segments sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G & Apart).
split;[exact G|intros b k c l [O|S];[exact(Apart b k c l(Inc b k O))|exact(Avoid r I b k c l S)]].
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map table_address(old++fresh))).
{ rewrite map_app in ND;exact(proj1(nodup_app_inv _ _ ND)). }
assert(Src:forall r,List.In r sources ->table_bytes r=32 ->reusable_instance_ready s hp r /\w2n tx+72<=w2n(table_address r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B & Key & Str & Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min & Ak & An & Ao & _ & Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Low:forall b k,merge_records bs tx b k ->w2n b+k<=w2n tx+72).
{ intros b k [(-> & ->)|(-> & ->)];lia. }
destruct(merge_source_top s hp (merge_records bs tx) bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U
(fun b k O=>Bounds b k(Inc b k O)) K L T (or_introl(conj eq_refl eq_refl))(or_intror(conj eq_refl eq_refl))
Rows Fields Src Pair Low)as(others & Top & Cover).
destruct(merge_directory_seed s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw & Seed).
destruct(merge_run_route s z ret Run)as(y & Route & Tail).
destruct(merge_words_entry initial s y hp _ bs tx arr old others _ bw _ M At Route
(top_add_gap s hp _ bs tx arr old others Top) Seed z ret Tail)as(EndRows & Words & Zero).
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exists y;split;[exact Route|split;[exact Tail|]].
intros Nil;apply Zero;rewrite Nil;intros v(r & I & _);contradiction.
Qed.
End QcWV.

Module QcWW.
Import QGi.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qn0 QkJ QagV QmF QJF QbX Ql9 Qam Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qao QGW Qb3 Qac Qae QRd QhZ.
Import QFy Qc4 Qev Qb0 Qka Qaz QeG QfO Qa5 Q08 QN QT.
Import Quh Qoo QrY QM5 QiX QcB QEN QlE QsV QdC Qa0 Qkm QcA Qs9 QG Qbu QaO Qau Qbx QdX.
Import finite_map.
Import string.
Import mlstring.
Import QFj QaY Qbg Qav Qak.
Import QMU Qka QaX Qg7.
Import QvQ QbB QmF QbZ.
Import Qag Qce QLq.
Import Qok QbV QbL QbI Qam Qa2 Qa3 Qaz QaD Qae QZ QaJ Qar QagV QfO QU QJ Qau QdL QeX Qdj.
Import alignment.
Import QauU Q1v QOl QaH.
Import Qbl QLq Qok.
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
Import QN QT QU QaB Qat QQ Qag Qce QaM QaG Qae QbP QaC QZ QfS QeY Qdj QcD Qba QaI.
Import QJ Qaf Qbs Qch Qjd QbB Qf3 Qai QbJ QG.
Import Qga QfH QbZ.
Import Qaa QjF Qj7 Qj8 QhE QcU Qcg QcF QcV Qad.
Import QjG Qg9 Qie Qac.
Import QcH Qft QhO QaP.
Import Qg5 Qe9 QeQ.
Import alignment.
Import Qj9 Qg4 QdT.
Import QjO.
Import Qkg Qeb Qgi.
Import QiN.
Import Qki Qkj.
Import QY QaD.

Import Qbx Qg9 QaZ.
Import Qln Qam QbI Qq5.
Import Qqv.
Import QQ0 QQG QaSs QjN Qie QiM Qib Qaj QeN.
Import QSh.
Import QaTI Qnm Qbe QuV QDh QaS Qah Qbb Qdc QauU Qbj QaX Qar Qa3 QaJ Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).

Import QqE Qgo QHG QKa QfO Qaz.

Import QaMI Qaeu QoW Qpm QbYh Qok.

Import QIp QaoJ QbEv QqS QarL Qcg.

Import QbYi QbwZ QaQ QyD Qtd Qhz Qjm Qad.

Import Qavh Qup QpS Qu7 Qaa2 QbL QaX QcWV Qagq Qth Qsg Qbn Qac Qaw QZ Qas QBq.

 
Import Qh1.
Theorem builder_merge_rows (initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial(function_body guestFn_merge_tx_into_block)en ->
state_frame en=state_frame next ->evaluate(function_body guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
state_frame t=state_frame z ->
(exists Z,indexed_storage_loop_state next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
storage_iterator_rows next hp0 sources Z /\storage_iterator_directory next tx hp0 outer sources /\
account_scan_workspace next bs tx buf arr msg owns Z /\stable_source_rows next bs tx sources /\
builder_storage_peer_facts next bs bo buf(storage_iterator_segments sources)) ->
builder_rows_carry b bs bo arr tx buf lo next ->
(forall a,contained_word tx 72 a ->memory next a=memory b a) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
transaction_fields_after_record b tx ->
(forall r,List.In r sources ->w2n tx+72<=w2n(table_address r)) ->
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) ->
(forall bw,gas_cell next bs 32=panSem.Word bw ->root_known_empty next bw) ->
rows_at_base t bs arr /\owns_kept(merge_gap bs arr)next t /\
exists y,follows_route five_unions(function_body guestFn_merge_tx_into_block)en after_direct_unions y /\
evaluate(after_direct_unions,y)=(Some(panSem.Return ret),z) /\(sources=nil ->withdrawal_empty_outer y).
Proof.
intros owns M At E Run Exit (X & Loop & R & D & W & St & Peer) (_ & Rows & _) Tx Order Front Low Before Fit K L T Fields Floor Pair Empty.
pose proof(indexed_storage_loop_frame next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp & os & fs & ws & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(FieldsE:transaction_fields_after_record en tx).
{ apply(transaction_field_floor_frame b en tx Fields).
intros spec I;pose proof(tx_record_offsets spec I).
transitivity(gas_cell next tx(record_offset spec));[exact(f_equal(fun x=>gas_cell x tx(record_offset spec))E)|].
unfold gas_cell;apply Tx;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,gas_cell en bs 32=panSem.Word bw ->root_known_empty en bw).
{ change(forall bw,gas_cell(state_frame en)bs 32=panSem.Word bw ->root_known_empty(state_frame en)bw);now rewrite E. }
destruct(merge_registered_rows initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns hp0 outer sources X
M At (proj1 En) (account_workspace_frame next en bs tx buf arr msg owns X E W)
(stable_source_frame next en bs tx sources E St)(builder_storage_peer_frame next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T (represented_rows_frame next en bs _ E Rows) FieldsE
(storage_iterator_directory_snapshot next en tx hp0 outer sources D(storage_outer_snapshot_frame next next en tx E(storage_outer_snapshot_start next tx))Ts)
(storage_iterator_rows_frame next en hp0 sources X E R) Floor Pair EmptyEn Run)as(Final & Words & Route).
split;[exact(represented_rows_frame z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End QcWW.

Module QaIU.
Import Qbi4 Qim.
Import QbnP Ql2 Qq9 QZ Qh1.
Import QbgR QZh.
Import Qai0 Qd0 QU.
Import QBL QMw QkC.
Import QcWM Qhz Qbtt Qakt QbH.
Import QpS.
Import QU8.
Import Qap1 QXf Q1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qamf QdI QNN QQe QaQ QQ QG Qaa Qac Qab QN QT Qaf QJ Qlf QbG Qaz QKm QyC QdL Qdj Qt2 Qh2 Qaj Qa6 Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qat8 QaIS Qatv QaH Qaw QY Qas Qbn QU QbB Qh8 QjU QbZ Qfe QyC Qaf Qa7 QdL QgO Qaj QZ Q0M QatR Qbh QNN QJ.
Import alignment.
Import QaG9 QrB Qep Q1U QaIR QOr QaFr QaDN Qrx Qd0 Qcc Qap Qai QaY Qej.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import QaHa QaJB.
Import panLang.
Import QaSK QPC Qcu QfP Qah QKD QrB QNN Qbj QaJ QlX Qdu Qbe Qbw QaS Qa2 QaM.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import QwB QGi.
Import Qui QIz QbI QaH Qar Qam Qad Qfy.

Import QaUR QaVD Qa51 Qtd QvG QpS Q1U QaQ Qhz.

 

Import Q2o.
Import QaJ8.
Import Qai0.
Import Qup Qagq.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth QaKa.
Import list.
Import pan_commonProps.
Import Qaz QbX Qb4 Qd1 Qap.
Import QdK QbN Qd9 QgF QbV QbL Qar Qbj Qa2 QjS Qhh Qbd QaS Qds QiB QdE QbU Qk1 QiI Qam Qd3 Qad.
Import QaH Qr2 Qaw.
Import QaJ Qia QuG Qi4 QFi QaX QU Qaa QQ QN QT Qaf QJ QaD QY QaG Qbw.
Import Qby QhT Qde Qbh QaQ QaE Qfx Qcw Qa3 Qbe Qb8 Qcr QjV Qdq.
Import Qas.
Import Base.
Import words alignment.
Import QT QU Qb4 QaE Qfx Qdh QQ Qbd Qg2 Qac QJ Qhr QaH QN Qam Qad Qae.
Import Qbh Qa2 Qb8 Qcr QaS QaX.
Import Qbb Q82 Qej Qql Qah.
Import Qh1 Qrx QVH.
Import Qbn Qaw ProtectedGlobal Qab QZ QCc QauE QhT.
Import QaG QUa Qid Qavb.
Import Qvq QavR Qayb QaGX QRv QlV QagG Qaah QlN Qnt Qaeh QIk QO5 QcT QbI QgZ QG Qds.
Import Qui QaWF Qaff Q7J Qh2 QdL Q1U Qep Qakv QLT Qh8 Qas QfI QdI Qye QNN QaeD Qal0.
Import Qblo QpS QaKb.
Import Qbn3 Qapy QaY QZh.
Import Qrt Qa4r.
Import QaKc.
Import QbwY Qtd Qamk QaVC QaQ Qhz.

Import QBq QbSK Qco0 QbEu QaPg Qok Qaz.
Import QbAH Qth QrB.
Import Qsg QqS Qpm.


Import Quk Qco1 Q2o Qup QFL Qa3 Qbe QbL Qar QY.
 
Lemma source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/ X b n) ->
named_storage_index_span s dir buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
(forall p k,X p k ->w2n fence<=w2n p) ->
builder_storage_peer_facts s bs bo buf X.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Span Before Hi Above hp r ix Ptr (_ & (_ & Slot) & _ & _ & _ & Ready & _) Name Width Live.
assert(h=hp)by(unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(row_binding_member s bs _ os account_index_table Block ltac:(apply List.in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq & Apart).
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(r=q)by(apply(reusable_address_unique s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold segment_apart;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold segment_apart;lia.
Qed.

 
Import Qavh Qco2.
Import QcWP Qavg QcWU QQC QcWW QvQ Qre Qur QkC QyN QXf Qr2 Qgo Qcg.
Import QoW QaoJ.
Import QqE QfO Qh1 QZ.
Definition incorporation_output_words (en t:state 64 HostMemory.HostMemory)bs bo:=
(forall off,16<=off /\off+8<=72 ->memory t(bo+n2w off)%w=memory en(bo+n2w off)%w) /\
forall a,w2n(block_key_address bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory t a=memory en a.

Lemma incorporation_output_frame (en b final t:state 64 HostMemory.HostMemory)bs bo arr tx buf lo:
state_frame b=state_frame en ->builder_rows_carry b bs bo arr tx buf lo final ->
owns_kept(merge_gap bs arr)final t ->
lo<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->
w2n bo+88<=w2n arr ->incorporation_output_words en t bs bo.
Proof.
intros Frame(_ & _ & Gap & Out) Merge Low Key BO Above.
assert(Keep:forall a,w2n(block_key_address bs)<=w2n a ->w2n a+8<=w2n arr+128 ->memory t a=memory final a).
{ intros a L U;apply(Merge _ _ a(conj eq_refl eq_refl));unfold contained_word,receipt_region_size;lia. }
split.
- intros off FitOff;assert(Fit:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia).
rewrite Keep by lia;rewrite(Out off FitOff);exact(f_equal(fun x=>memory x(bo+n2w off)%w)Frame).
- intros a L U;rewrite Keep by lia;rewrite(Gap a ltac:(unfold contained_word;lia) ltac:(lia) L).
exact(f_equal(fun x=>memory x a)Frame).
Qed.

Theorem driver_incorporation_rows input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address (wanted:word 64->Prop):
let seed:=first_beacon_physical_regions en dir buf packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start output_init out ->reached output_init out system_incorporate_call en ->
w2n(block_key_address bs)+52<=w2n dir ->w2n dir<=w2n buf ->storage_key_order bs tx ->w2n(block_key_address bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/system_early_catalog_cells pl bo a) ->
sourceBase<=w2n msg ->Tables en ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation en msg ->
(forall a,wanted a ->index_scan_word owns lo bs arr buf a) ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock t ->
storage_index_protected en bs tx buf arr ->rows_at_base en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_call en ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->w2n bs+80<=w2n(block_key_address bs) ->w2n bo+72<=floor ->
let P:=fun t=>floored_live t bs pl rows n bo arr tx livefloor log kbuf address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin) ->
let bytes:=w2n stop-w2n packet in
runtime_tables_owning tailfin bs tx msg fence first owns ->
96<=bytes ->w2n msg+176<=w2n packet ->
memaddrs en=memaddrs tailfin ->be en=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->
runtime_catalog_before en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
gas_cell en dir 24=Word(n2w 0) ->
message_warm_order tailfin msg ->
transaction_fields_after_record tailfin tx ->block_outer_empty tailfin bs ->
evaluate(system_incorporate_call,en)=(None,t) ->
exists b final hp0 outer sources,
reached system_incorporate_call en builder_incorporation_call b /\
evaluate(builder_incorporation_call,b)=(None,final) /\state_frame b=state_frame en /\
storage_iterator_directory b tx hp0 outer sources /\
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) ->sources=nil) /\
(
((exists v,registered_storage_table sources v) ->
wanted (pl+n2w 48)%w /\
initial_scan_cache b bs pl tx msg fence first seed /\
forall mid,reached builder_incorporation_call b storage_outer_tail mid ->
let Loop:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\storage_index_protected u bs tx buf arr) /\index_message_separation u msg) /\index_scan_observations b u tx wanted /\storage_outer_snapshot mid u tx in
(forall s X,reached storage_outer_tail mid(function_body guestFn_idx_start_storage)s ->Done s ->scan_headers s msg ->Loop X s ->account_scan_workspace s bs tx buf arr msg owns X ->scan_payload mid s bs pl msg X ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->scan_payload mid t bs pl msg (read_mark_regions s t X))) ->
rows_at_base t bs arr /\incorporation_output_words en t bs bo /\builder_rows_carry b bs bo arr tx buf lo final /\index_scan_observations b final tx wanted /\
((forall a,system_early_catalog_cells pl bo a ->wanted a) ->
(forall y,sources<>nil ->reached system_incorporate_call en outer_stage y ->
inner_merge_entry_pairs y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t /\
(forall a,system_early_catalog_cells pl bo a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg
(X & Ext & RegE & Work) KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(publish_block_outer tailfin en bs tx msg fence first owns packet bytes Rt (or_intror(conj eq_refl eq_refl)) Len Packet Keep Fields0 Em0)as(Fields & Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as At.
destruct(returning_merge_stages en t (path_code _ _ (proj1 M) _ _ At) Run)as(b & final & x & z & rv & Build & BRun & Frame & Merge & Ex & Eval & Exit & Time).
destruct(driver_source_seed tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address
Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0 & outer & sources & HeapB & WarmB & FitB & Nil & Floor & Pair & Dir & Rows & Inside & Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites.
pose proof(reached_return_time _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(indexed_account_scan_frame en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(account_workspace_frame en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal (@globals 64 HostMemory.HostMemory)Frame).
destruct(builder_step_sources input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources (w2n hp0-w2n fence)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G) ltac:(now rewrite G)
L F I Before Hi Align (index_separation_same_frame en b msg Frame Stable) Words U P (N.le_trans _ _ _ Cut Ct)
(storage_index_protected_frame en b bs tx buf arr Frame Cb)(represented_rows_frame en b bs _ Frame Rb) BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor (block_empty_frame en b bs Frame Em) Dir Rows Inside WarmB FitB Seed (account_ceiling_entry en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)
ltac:(intros q Q;unfold heap_ptr_at in Q,HeapB;rewrite HeapB in Q;injection Q as <-;lia) Sites BRun)as(Post & Carry & Tx & Obs).
assert(Empty:block_outer_empty final bs).
{ destruct Post as(Z & _ & _ & _ & _ & St & _);exact(stable_source_empty final bs tx sources St). }

assert(FB:transaction_fields_after_record b tx).
{ change(transaction_fields_after_record(state_frame b)tx);now rewrite Frame. }
unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L.
destruct(builder_merge_rows start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo
M (reached_trans _ _ _ _ _ _ At Merge) Ex Eval Exit Post Carry Tx ltac:(lia) ArrFloor ltac:(lia) ltac:(lia) BOend ltac:(lia) ltac:(lia) ltac:(lia) FB Floor Pair Empty)as(Result & Gap & y & Route & Tail & ZeroTail).
split;[exact Result|split;[exact(incorporation_output_frame en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All Pairs.
destruct Post as(Z & Loop & _).
pose proof(registered_scan_packet_view final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(registered_scan_with_tables final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Loop)))as CatalogEnd.
assert(Side:withdrawal_empty_outer y \/inner_merge_entry_pairs y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop).
{ destruct(classic(sources=nil))as[NilS|Used];[left;exact(ZeroTail NilS)|right].
exact(Pairs y Used(reached_trans _ _ _ _ _ _ Merge(route_reaches _ _ _ _ _ Route))). }
destruct(routed_catalog_merge start x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv
M (reached_trans _ _ _ _ _ _ At Merge) Route Tail Packet
(growing_runtime_catalog_frame final x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ex CatalogEnd) Side)as(End & Rest).
split;[exact(growing_runtime_catalog_frame z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(state_frame t)a=memory(state_frame en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a W)(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a(All a W)))).
Qed.
End QaIU.

Module Qds5.
Import Qap.
Import Qdh.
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
Import Qam Qad QZ Qar QG QQ QJ QU.
Open Scope N_scope.
Import QaQ Qu6 Qa2 Qbe Qa3.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qap.
Import Qar Qa2 Qam Qad.
Import QaX QU QQ QJ.
Import Qbh QaQ Qa3 Qbe Qb8.
Import Base.
Import words alignment.
Import QU QZ QQ QJ Qam Qad.
Import Qbh Qa2 Qa3 Qbe Qb8 QaX QaQ.

Import Qu6.
Import Qdh.
Import Qbi3 Qok.
Import QkL.
Import QaNv Q7k Qc2 Qai.
 
Theorem packet_keeps_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first (owns:word 64->N->Prop):
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
w2n msg+176<=w2n packet ->owns packet bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,heap_ptr_at s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
rows_at_base s bs arr ->rows_at_base t bs arr.
Proof.
intros Runtime (hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & _) After Own Dom Byte WriteAll R0.
pose proof Runtime as(h & os & fs & ws & Ptr & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tr & Warm & Gr & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,lookup_layout_cell bs tx msg ((os++fs)++ws) a ->memory t a=memory s a).
{ intros a [BB|[TT|[Msg| (r & b & size & I & Seg & Cell)]]];apply Write;unfold contained_word in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b size Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold segment_apart in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.

Import Parameters.
Import QG.
Theorem mark_packet_rows {F}(start s t:state 64 F)lower rv bs pl rows n bo arr tx log buf cell dir floor packet (stop:word 64) msg fence first (owns:word 64->N->Prop):
w2n sponge_frontier<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start system_mark_dec s ->
has_word s(strlit "out")packet ->
evaluate(system_mark_dec,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
runtime_tables_owning s bs tx msg fence first owns ->
runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
rows_at_base s bs arr ->rows_at_base t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own R.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:valid_heap_mark hp).
{ unfold valid_heap_mark;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(system_mark_allocated_footprint start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
refine(packet_keeps_rows s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Tables Catalog Msg Own Dom Byte _ R).
intros h Ptr a Small Away.
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
apply Write;[exact Small|intros ->;rewrite frame_slot_offset in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qds5.

Module QKq.
Import Qap.
Import Qaz.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaw Qas Qbn Qb0 QaR QU QbB Qac QaY Qai Qak Qaa QG QQ QN QT Qaf QJ.
Import QoF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).


Import QbX Qav.
Import finite_map.
Import Q7k Qfe Qa1.
Import QcWx Qbwe.
Import QcWA Qclp Qaak.
Import QaK QY QcWB.
Import QaIU Qok Qds5 Qakt Q0l.
 
Definition joined_incorporation {F}(sys fin:state 64 F)rv bs pl rows n bo arr cell:Prop:=
exists before mark last packet tx log buf directory floor msg fence tab (stop:word 64),
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_call,before)=(None,mark) /\
evaluate(system_mark_dec,mark)=(Some(panSem.Return rv),last) /\state_frame fin=state_frame last /\
system_builder_geometry sys bs tx arr buf floor /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
w2n arr+128<=w2n packet /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
rows_at_base mark bs arr /\
((forall off,16<=off /\off+8<=72 ->memory mark(bo+n2w off)%w=memory before(bo+n2w off)%w) /\
forall a,w2n(block_key_address bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory mark a=memory before a) /\
(forall a,system_early_catalog_cells pl bo a ->memory mark a=memory before a) /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab)packet stop in
growing_runtime_catalog bs pl rows n bo arr tx log buf cell directory msg fence tab floor owns packet(w2n stop-w2n packet)mark.
Theorem joined_system_return input ctxt s0 k b sys fin rv lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->
reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n cell+8<=w2n bs ->
(forall s t child,reached body sys prepared s ->active_child s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,system_early_catalog_cells pl bo a ->memory t a=memory s a) ->
joined_incorporation sys fin rv bs pl rows n bo arr cell ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
prior_withdrawal_catalog fin bo arr pl rows n bs cell /\gas_cell fin bo 64=gas_cell sys bo 64 /\
rows_at_base fin bs arr /\
forall u v,reached body sys system_incorporate_then_mark u ->evaluate(system_incorporate_call,u)=(None,v) ->
incorporation_output_words u v bs bo.
Proof.
intros D start Beacon Local Root Run Cut U P Cell Words Merge C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(system_output_ancestor start sys body (proj1 M) eq_refl eq_refl Root)as(out & Out & Site).
destruct Merge as(before & mark & last & packet & tx & log & buf & directory & floor & msg & fence & tab & stop &
At & Packet & Inc & Mark & RetFrame & Geo & J & Early & Room & Ext & Rows & Output & Keep & Gr & Safe).
assert(Visit:reached body sys system_mark_dec mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:has_word mark(strlit "out")packet)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Inc);exact Packet).
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Sponge:w2n sponge_frontier<=w2n bs).
{ pose proof C as((BG & _) & (old0 & h0 & key0 & j0 & owner0 & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _ & Sp & _) & _).
rewrite BG in B0;injection B0 as <-;exact Sp. }
pose proof(mark_packet_rows start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ Root Visit) OutM Mark ltac:(lia) Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl)) Rows)as LastRows.
assert(Block:w2n bs<=w2n packet).
{ destruct Gr as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & _);lia. }
pose proof(child_catalog_words_from_execution input ctxt s0 k b out sys lower bs pl rows n bo arr cell D Beacon Local Out Site ltac:(rewrite Run;exact Cut) C Cell U P Words)as ProcessCells.
pose proof(system_catalog_cells_before_merge input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before
D Beacon Local Out Site U P Cut Run C Cell At (system_process_words_from_child input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv (system_early_catalog_cells pl bo) D Out Site U P Cut Run C Cell ProcessCells))as Earlier.
pose proof C as(Payload & (old & Journal) & _);pose proof(proj1 Payload)as Bs.
destruct(recover_runtime_early_fields sys mark bs pl rows n bo arr tx buf floor old msg fence tab _ (path_code _ _ (proj1 M) _ _ Root) Visit Geo Gr Payload Journal (fun a F=>eq_trans(Keep a F)(Earlier a F)))as(Inputs & Fields).
pose proof(timed_mark_catalog_and_count input ctxt s0 k sys fin mark last rv packet bs pl rows n bo arr tx log buf cell directory floor old old msg fence tab stop lower
D U P Cut Root Run Visit Mark RetFrame Geo Journal Bs J OutM Early ltac:(lia) Inputs Fields Room Ext Gr Safe)as Fin.
destruct Fin as(Cf & Count);split;[exact Cf|split].
- destruct Journal as(h & key & j & hdr & t0 & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Read) & _).
destruct(Read 64 old (or_intror(or_introl eq_refl)))as(_ & _ & V);rewrite Count;exact(eq_sym V).
- split;[exact(represented_rows_frame last fin bs _ RetFrame LastRows)|].
intros u v Ru RunU.
assert(u=before)by exact(incorporate_site_unique sys u before(path_code _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in RunU;injection RunU as <-;exact Output.
Qed.
End QKq.

Module Qcd8.
Import Qaq QZ QfD.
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
Open Scope N_scope.
Import QY QU.
Import QJ QQ.
Import QbM.
Import QbS.
Local Opaque evaluate.
Import QaR Qaf QG.
Import SourceSemantics.
Import Qak.
Import Qab.
Import asm.
Import panLang.
Import Parameters.
Import Qav.
Import SourceSemantics Parameters.
Import QaK.
Import Qai.
Import QyM Qwo QK3 Qatr.
Import QeO.
Import Qqu QdR Qjl Qkl.
Import QIP Qih Q2e Qpg QUg QaP.
Import QF7.
Definition fresh_beacon_word (ev rec a:word 64):=
(exists i,List.In i [8;16;88;136;232] /\a=(ev+n2w i)%w) \/
(w2n rec+104<=w2n a /\w2n a<w2n ev).

Definition fresh_beacon_packet {F}(s:state 64 F) ev rec:=
full_packet s ev rec /\(exists l,gas_cell s ev 88=panSem.Word l /\bank_placement s ev rec l /\gas_cell s l 16=panSem.Word(n2w 4)) /\
(forall a,owned_packet_cell s ev a ->fresh_beacon_word ev rec a) /\
forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->w2n rec+104<=w2n data.

Lemma fresh_beacon_frame {F}(s t:state 64 F) ev rec:
fresh_beacon_packet s ev rec ->memaddrs t=memaddrs s ->
(forall low,allocated_through low(globals s) ->allocated_through low(globals t)) ->
(forall a,fresh_beacon_word ev rec a ->memory t a=memory s a) ->
fresh_beacon_packet t ev rec.
Proof.
intros(Pk & (l & Slot & Pl & Cap) & Loc & Data) Dom Heap Keep.
assert(W:forall a,owned_packet_cell s ev a ->memory t a=memory s a)by(intros a A;exact(Keep a(Loc a A))).
assert(E:forall i,List.In i [8;16;88;136;232] ->gas_cell t ev i=gas_cell s ev i)
by(intros i I;apply Keep;left;exists i;auto).
split;[exact(full_packet_frame s t ev rec Pk Dom Heap W)|split].
- exists l;rewrite E by(cbn;auto);split;[exact Slot|split].
2:{ unfold gas_cell;rewrite W;[exact Cap|right;exists l;split;[exact Slot|exists 16;cbn;auto]]. }
intros b c B C;rewrite E in B,C by(cbn;auto 7);exact(Pl b c B C).
- split;[intros a A;exact(Loc a(owned_cell_transfer s t ev rec a Pk W A))|].
intros header data Name Start;rewrite E in Name by(cbn;auto).
apply(Data header data Name).
unfold gas_cell in Start;rewrite W in Start;[exact Start|].
right;exists header;split;[exact Name|exists 0;cbn;auto].
Qed.

Theorem beacon_open_packet input ctxt s0 k lower s ev rec0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec0) ->
fresh_beacon_packet s ev rec0.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k QG.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:frame_arena op)by(exists fp,sp;auto 7).
destruct(open_returns_record op z ret (path_code _ _ (proj1 M) _ _ Open) A Run)as(c & Ret & Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "evm_empty") D Open ltac:(cbn;auto))as Em.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(returned_frame_open_length op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Run)as Len.
pose proof(open_preserves_arenas op z _ Mo Arena Run Logic.I)as Az.
destruct(opened_placed_stack op z parent (n2w 0) msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Len Run Az)
as(ch & rec & Ret' & Ac & C & Low & Gap & Stack & _);rewrite Ret in Ret';injection Ret' as <-.
intros E R.
unfold active_child in E,Ac;rewrite (f_equal (@globals _ _) End:globals s=globals z),Ac in E;injection E as <-.
rewrite (f_equal (@globals _ _) End:globals s=globals z),C in R;injection R as <-.
assert(Ez:empty_word z)by(unfold empty_word in *;rewrite <-(f_equal (@globals _ _) End:globals s=globals z);exact Es).
destruct(installed_full_packet input ctxt s0 k op z (n2w 0) msg ret D Open K Arg Run Az Ez)
as(child & r & Ret0 & Cr & _ & Full).
rewrite Ret in Ret0;injection Ret0 as <-;rewrite C in Cr;injection Cr as <-.
destruct(frame_open_where input ctxt s0 k op z (n2w 0) msg ret D Open K Arg Run Az Ez)
as(child & r & Ret0 & Cr & Where).
rewrite Ret in Ret0;injection Ret0 as <-;rewrite C in Cr;injection Cr as <-.
destruct(frame_open_placement op z parent(n2w 0)msg ret Mo Em Ev Cur K Arg Run)
as(child & r & l & Ret0 & Cr & L88 & Pl).
rewrite Ret in Ret0;injection Ret0 as <-;rewrite C in Cr;injection Cr as <-.
destruct(frame_open_places_fresh_log_buffer op z parent (n2w 0) msg ret Mo Ev Cur K Arg Run)
as(c1 & r1 & Rc1 & _ & _ & _ & _ & (l1 & d1 & _ & _ & _ & Slot1 & _ & _ & Cap1) & _).
rewrite Ret in Rc1;injection Rc1 as <-;rewrite L88 in Slot1;injection Slot1 as <-.
apply(fresh_beacon_frame z s c rec).
- split;[apply Full;destruct Fr as(_ & Roof & _);lia|split;[exists l;auto|]].
split.
2:{ destruct(frame_open_places_fresh_log_buffer op z parent (n2w 0) msg ret Mo Ev Cur K Arg Run)
as(c0 & r0 & Rc & _ & Rr & _ & _ & _ & Data).
rewrite Ret in Rc;injection Rc as <-;rewrite C in Rr;injection Rr as <-;exact Data. }
intros a A';destruct(Where a A')as[->|[->|W]];[left;exists 88;cbn;auto|left;exists 136;cbn;auto 7|now right].
- exact(f_equal (@memaddrs 64 _) End).
- rewrite (f_equal (@globals _ _) End:globals s=globals z);auto.
- intros;rewrite (f_equal (@memory _ _) End:memory s=memory z);reflexivity.
Qed.

Import Qsb Qcv QbR Qf2 QgR Qax Qd2 QaN QaF.
Local Example prepare_heap_checks:check_marks [] depth_prepare=true /\writes_other_heap depth_prepare=true /\
excludes_site mem_init_mark after_memory_init depth_prepare=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma beacon_preparation_floor {F}(s t:state 64 F):
mapped s ->evaluate(preparation,s)=(None,t) ->
forall low,allocated_through low(globals s) ->allocated_through low(globals t).
Proof.
intros M Run low L.
destruct(QaN.source_work_total statement_steps preparation s)as(cost & Work).
destruct(normal_preparation_mapped_trace s t cost(proj1 M)Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & Dom & Visit)].
- now rewrite (f_equal snd Same:globals t=globals s).
- rewrite (f_equal snd Out:globals t=globals z).
destruct prepare_heap_checks as(Marks & Pure & No).
rewrite <-(f_equal snd In:globals en=globals s) in L.
exact(resuming_marked_heap_floor depth_prepare en z low _ Ce Marks Pure No L Call I).
Qed.

Lemma fresh_beacon_outside ev rec a:
frame_record ev ->w2n rec+104<=w2n ev ->fresh_beacon_word ev rec a ->
handler_outside ev rec a /\a<>(rec+n2w 24)%w /\scratchStart<=w2n ev.
Proof.
intros (Low & Roof & _) Gap W;change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(G:w2n rec+104<=w2n a).
{ destruct W as[(i & I & ->)|A];[rewrite O by(cbn in I;intuition lia)|];lia. }
split;[split|split;[|exact Low]].
- intros i I E;apply(f_equal w2n)in E;rewrite O in E by(cbn in I;intuition lia).
destruct W as[(j & J & Eq)|A];[rewrite Eq,O in E by(cbn in J;intuition lia);cbn in I,J;intuition lia|lia].
- intro E;rewrite E in G;rewrite frame_slot_offset in G by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;rewrite E in G;rewrite frame_slot_offset in G by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qcd8.

Module Qb5A.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qq4 QL6 QGP QKn QLA QvX Qcb QcZ QcI.
Import Qk0 QFG Q9U Q2M Qso QbB QmM QuQ Qbi Qd8.
Import QaaX Q07 QeO Qet Qpb QIE.
Import QZp QAf Qh7 Qd2 QGO Qfa Qdd Qbz.
Import QQn.
Import Qaau QiQ QtW Qsd Qca QhK Qa6.
Import QAE Qps QgK Qbg QaW Qab QaK.
Import Q68.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import Q8j.
Import Qaa9 Qab3 QdP QO2 Qd7 Qah ProtectedGlobal.
Import QPk QaYX.
Theorem normal_preparation_placed input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
placed_stack s child ->
reached(function_body guestFn_process_unchecked_system_transaction)sys prepared post ->active_child post child /\placed_stack post child.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Stack AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(reached_system_preparation_succeeded sys s post (path_code _ _ (proj1 M0) _ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,journal_child_exit false s finish t (ValWord child) ->active_child finish child ->placed_stack finish child ->active_child post child /\placed_stack post child).
{ intros finish (z & Site & Eq & Tail) Ac S. assert(z=post)by(exact(unique_system_prepared sys z post (path_code _ _ (proj1 M0) _ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold active_child;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|exact(placed_stack_same_data finish post child Eq S)]. }
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Cause)].
{ exact(Placed s Skip (proj1(proj2 Layout)) Stack). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:dispatch_order dispatch(child+n2w 168)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun);exact Ev. }
assert(Words:forall j,List.In j [8;16;232] ->gas_cell finish child j=gas_cell s child j).
{ intros j Member;assert(O:dispatch_order dispatch(child+n2w j)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_stack_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(gas_cell(state_frame finish)child j=gas_cell s child j);rewrite End;change(gas_cell ended child j=gas_cell s child j);rewrite Held.
change(gas_cell(state_frame dispatch)child j=gas_cell s child j);rewrite Frame;change(gas_cell depth child j=gas_cell s child j);unfold gas_cell;now rewrite Mem. }
destruct Stack as(base & h & cap & fp & sp & Ptr & Ht & Cap & Size & Limit & Low & Fits & Sp & Fp & Floor0 & Ordered & Upper).
assert(O:scratch_order(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(normal_depth_scratch_order depth finish rv _ (proj1 Md) O PrepRun)as(f & p & Fz & Sz & Both).
pose proof(full_globals_sound _ _ (@checked_keys_sound _ _) _ depth_keeps_frame_floor depth finish _ (proj1 Md) PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in Fz;injection Fz as <-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia].
Qed.
End Qb5A.

Module Qb5B.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4b QaUD Qbiv QaIF QbX QdK QbN Qas QxF Qet QeO Qfa Qh7 QAE Qaav Q68 Q8j QY Qbz Qca QbB Qbi QaR Qa6 QbG Qai QaA Qac QaY Qak QU QN QT QJ Qaf QQ QG Qab Qaa Qa9o Qa9p QbeE QbeF QaK Qav Qbs QHT Qaw Qco Qbn Qx2 QXO Qa1F QpB QaD QiQ QtW QhK Qjq QZ.
Import QoF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qbgp.
Import Qb5A QHh Q9M QdP.
Theorem actual_system_prepared_stack input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared post ->active_child post frame ->placed_stack post frame.
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_before input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as System.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out After)(child_tail_preparation_site after))).
assert(TimeA:lower<=clock after)by(pose proof(reached_return_time _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(initialized_preparation_stack input ctxt s0 k lower after D Un Pn Prep TimeA)as(c & rec & _ & _ & _ & A & _ & _ & Stack).
pose proof(proj1(proj2 Layout))as Actual;unfold active_child in A,Actual;rewrite Actual in A;injection A as <-.
assert(Active:active_message_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(narrow_message_tables after bs tx msg fence first _ _ Cover Wa)).
destruct(normal_preparation_placed input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut) Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V & Placed).
unfold active_child in Ev,V;rewrite Ev in V;injection V as <-;exact Placed.
Qed.
End Qb5B.

Module Qcd9.
Import QyR Qaw.
Import QaY.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.

Import Parameters.
Import QG QQ Qag.
Import Qaa Qad Qae.
Import SourceSemantics.
Import Qab Qak QaD.
Local Opaque guestAst guest_table.
Import lemmas.
Import Qav QY Qap.
Import Qay.
Import Qac.
Import Qam.
Import alignment.
Import QFh Qa6.
Import Qbn.
Import Qfa Qbz QiQ QarA Qaqt QahV Qca Qaq QR1 QFa.
Import QaDI.
Import QhK QaTw QaOX QJs.
Import QaSw.
Theorem delegation_guard_packet_field input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
reached dispatch_body en delegation_guard_tail gate ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->handler_frame_cells child ->frame_record child ->gas_cell en child 112=Word msg ->
active_message_tables gate bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->
List.In j [8;16;88;136;232] ->dispatch_order en(child+n2w j)%w ->message_warm_handle gate child msg ->evaluate(delegation_guard_tail,gate)=(Some(panSem.Return rv),ended) ->
(gas_cell ended msg 136=gas_cell gate msg 136 /\gas_cell ended child j=gas_cell gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:untouched_dispatch_slot j /\ j<>64 /\ j<>184)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold untouched_dispatch_slot;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(final_dispatch_heap_word start en u ended lower child msg rv a M (declaration_base _ _ _ D) U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n heap_limit)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:dispatch_recipient_word en msg x /\dispatch_recipient_word en msg y).
{ split;[left;unfold contained_word;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a [->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached dispatch_body en after_delegation_test u ->evaluate(after_delegation_test,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(final_dispatch_slot en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(finished_delegated_buffer gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached delegation_guard_tail gate after_delegation_test end_arm /\evaluate(after_delegation_test,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=add_interval base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(copied_warm_handle gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:leaf_table_slot copied child 168 tab)by(split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact Wc]).
destruct(finished_warming_words copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto) ltac:(left;left;right;auto) (or_introl Reg) ltac:(pose proof(w2n_lt stop);lia) (allocated_message_query key stop base Al Gap) Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(delegated_message_code_words input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i [104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite frame_slot_offset in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x (memory post x) Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(delegated_result_slot en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold heap_ptr_at in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a [->| ->];apply Wcopy;[left;lia|right;change(w2n heap_limit)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp (w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n heap_limit)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:dispatch_recipient_word en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:framed_table_word owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc (or_introl Reg)(forget_recipient_order en msg a O)))).
change(memory(state_frame end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed (proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.

Import Qwo QaR.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QK3 Qkl QaIw QO2 Q4r Qet Qd2.
Theorem packet_order_at_dispatch {F}(start x en entry:state 64 F) lower child rec a:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->
reached preparation x depth_prepare en ->memory_globals en=memory_globals x ->
reached depth_prepare en dispatch_body entry ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=w2n a ->dispatch_order entry a.
Proof.
intros M B U P Rx T (Fr & Ev & r & Cur & Gap) Re Eq Visit Rc Above;pose proof(proj1 M)as C;rewrite Rc in Cur;injection Cur as <-.
destruct(preparation_open_field_path start x C Rx)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(opening_uses_clock op z ret Run)as Tick.
pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
destruct(open_preserves_arenas op z _ (path_mapped _ _ _ _ M Open) Arena Run Logic.I)as(hp & fp & sp & Ptr & Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:guest_arenas en).
{ exists hp,fp,sp;split;[unfold arena_pointers;rewrite G,(f_equal (@globals _ _) End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(path_code _ _ C _ _ Depth)as Ce.
destruct(reached_depth_record_order start en C Depth)as(_ & other & R & Init);rewrite G,Rc in R;injection R as <-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(depth_observed_arenas start en u q M B Depth A Path Observer)].
destruct(depth_reached_order en u (w2n rec)q Ce Init Path Observer)as(lo & hi & Lo & Hi & Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qcd9.

Module QcC3.
Import Qaw.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU.
Open Scope N_scope.

Import Parameters.
Import QG QQ.
Import Qaa.
Import SourceSemantics.
Import Qab Qak QaD.
Local Opaque guestAst guest_table.
Import lemmas.
Import QY Qap.
Import Qac.
Import QbI Qam.
Import alignment.
Import Qbe.
Import Qb7.
Import alignment.
Import Qa6.
Import Qfa QiQ Qca Qaq Qh7 QFa.
Import QOq QJs QZp QGO QxF Qcm Quc Qpy QhK.
Import Qcd9.
Theorem system_dispatch_packet_word input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys dispatch_body en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
handler_frame_cells child ->frame_record child ->leaf_table_slot en child 112 msg ->message_warm_handle en child msg ->
system_recipient_inputs en msg bs ->active_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->dispatch_order en(child+n2w 168)%w ->
List.In j [8;16;88;136;232] ->dispatch_order en(child+n2w j)%w ->evaluate(dispatch_body,en)=(preparation_outcome false rv,ended) ->
gas_cell ended child j=gas_cell en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link (tab & Ev & ChildSlot & MsgSlot) Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(finished_system_recipient_site false _ _ en ended child msg rv (reached_root _ _) (proj1 Me) Ev Link (system_recipient_dispatch_inputs en msg bs Inputs) Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail recipient_code_site),site)=(preparation_outcome false rv,last))in Eval.
destruct(unary_finished_with_continuation false dispatch_body en site last _ _ _ _ _ _ _ ptr rv (proj1 Ms) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:active_message_tables ex bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,query_words ptr 20 a ->exists b len,base b len /\contained_word b len a).
{ intros a Owned;destruct(preblock_query_covered bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia) ltac:(lia) Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(dispatch_ext_code_words input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base (fun _ _ O=>O) D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia) Q Call)as(Ge & Word).
assert(Mp:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached dispatch_body en delegation_guard_tail gate /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ assert(Both:exists gate z,reached dispatch_body en delegation_guard_tail gate /\has_word gate(strlit "msg")msg /\state_frame gate=state_frame post /\evaluate(delegation_guard_tail,gate)=(preparation_outcome false rv,z) /\state_frame end_post=state_frame z).
{ exact(returning_delegation_guard _ _ _ _ msg rv (path_code _ _ (proj1 Me) _ _ Post) Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:active_message_tables gate bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,dispatch_recipient_word en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(state_frame gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(state_frame ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:message_warm_handle gate child msg).
{ exists tab;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ en _ _ (proj1 Me) dispatch_keeps_ev Site));exact Ev|split];unfold gas_cell;rewrite Obs;try assumption.
- right;split;[rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(delegation_guard_packet_field input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr (proj2 Link) Gg Order Floor J OrdLink Handle R)as(_ & Held).
change(gas_cell(state_frame ended)child j=gas_cell en child j);rewrite Final,Exit,Z;change(gas_cell z child j=gas_cell en child j).
rewrite Held;unfold gas_cell;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QcC3.

Module QcC4.
Import QajJ Qaj9.
Import Qcd8 Qcd9 QcC3 Qb2Q QLC.
Import QxF.
Import Qbk Qaw.
Import QaR.
Import QaY.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.

Import Parameters.
Import QG QQ.
Import Qaa Qad.
Import SourceSemantics.
Import Qab Qak QaD.
Local Opaque guestAst guest_table.
Import lemmas.
Import Qav QY Qap.
Import QbG.
Import Qac.
Import alignment.
Import Qk0.
Import QeO Qet.
Import Qsd Qbz.
Import QiQ QtW Qca QhK Qa6.
Import QAE QgK QaW QaK.
Definition dispatch_startup_fields {F}(s t:state 64 F) child msg:=gas_cell t child 112=Word msg /\gas_cell t msg 136=Word(n2w 0) /\(gas_cell t msg 168=Word(n2w 1) \/gas_cell t msg 104=gas_cell s msg 24).
Import QPk QaYX.
Import Qaj8 QgD Qcq QajK.
Import Qaa9 QHh QnF.
Definition operand_side {F}(s:state 64 F) child (rec:word 64):=
exists base cap,gas_cell s child 8=Word base /\gas_cell s child 232=Word cap /\
(w2n base+32*w2n cap<=w2n rec \/ w2n rec+104<=w2n base).
Theorem normal_preparation_buffer input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
placed_frame_buffer s child ->
reached(function_body guestFn_process_unchecked_system_transaction)sys prepared post ->active_child post child /\gas_cell post child 32=gas_cell s child 32 /\placed_frame_buffer post child /\
(forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,fresh_beacon_word child r a ->memory post a=memory s a).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Buf AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(reached_system_preparation_succeeded sys s post (path_code _ _ (proj1 M0) _ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,journal_child_exit false s finish t (ValWord child) ->active_child finish child ->gas_cell finish child 32=gas_cell s child 32 ->placed_frame_buffer finish child ->
(forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,fresh_beacon_word child r a ->memory finish a=memory s a) ->
active_child post child /\gas_cell post child 32=gas_cell s child 32 /\placed_frame_buffer post child /\
(forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,fresh_beacon_word child r a ->memory post a=memory s a)).
{ intros finish (z & Site & Eq & Tail) Ac Len S W. assert(z=post)by(exact(unique_system_prepared sys z post (path_code _ _ (proj1 M0) _ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold active_child;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|split;[unfold gas_cell;rewrite(f_equal fst Eq:memory post=memory finish);exact Len|split;[exact(buffer_data_transfer finish post child Eq S)|]]].
intros r C L a A;rewrite(f_equal fst Eq:memory post=memory finish);exact(W r C L a A). }
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Cause)].
{ exact(Placed s Skip (proj1(proj2 Layout)) eq_refl Buf (fun _ _ _ _ _=>eq_refl)). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:dispatch_order dispatch(child+n2w 168)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold active_child;rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun);exact Ev. }

{ assert(O:dispatch_order dispatch(child+n2w 32)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
pose proof(system_dispatch_buffer_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first 32 D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord (or_intror(or_introl eq_refl)) O Eval)as Word.
change(gas_cell(state_frame finish)child 32=gas_cell s child 32);rewrite End;change(gas_cell ended child 32=gas_cell s child 32);rewrite Word;change(gas_cell(state_frame dispatch)child 32=gas_cell s child 32);rewrite Frame;change(gas_cell depth child 32=gas_cell s child 32);unfold gas_cell;now rewrite Mem. }
2:{ intros r C Low a W.
assert(O:dispatch_order dispatch a).
{ apply(packet_order_at_dispatch start s depth dispatch lower child r a M0 (declaration_base _ _ _ D) U' P'
(reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At C).
destruct Layout as(_ & _ & r0 & Cr & Gap);rewrite C in Cr;injection Cr as <-.
destruct W as[(j & I & ->)|R];[assert(j<=232)by(cbn in I;intuition lia);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia)|];lia. }
assert(Held:memory ended a=memory dispatch a).
{ destruct W as[(j & I & ->)|R].
- exact(system_dispatch_packet_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord I O Eval).
- exact(system_dispatch_record_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first a D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord ltac:(lia) O Eval). }
rewrite (f_equal (@memory _ _) End:memory finish=memory ended),Held,(f_equal (@memory _ _) Frame:memory dispatch=memory depth),Mem;reflexivity. }
assert(O:dispatch_order dispatch(child+n2w 8)%w)by(apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia).
assert(B:placed_frame_buffer dispatch child).
{ change(placed_frame_buffer(state_frame dispatch)child);rewrite Frame;exact(buffer_data_transfer s depth child Eq Buf). }
change(placed_frame_buffer(state_frame finish)child);rewrite End.
exact(system_dispatch_buffer input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval B).
Qed.

Import Qa4b QaUD QbX Qas Qbn QXO.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Q9M.
Theorem actual_system_prepared_buffer input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared post ->active_child post frame ->gas_cell post frame 32=Word(n2w 0) /\placed_frame_buffer post frame /\
(forall r,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord r) ->operand_side post frame r /\fresh_beacon_packet post frame r).
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qak.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(returning_system_catalog_at_reserved_process_with_journal input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_before input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as System.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Out After)(child_tail_preparation_site after))).
assert(TimeA:lower<=clock after)by(pose proof(reached_return_time _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(initialized_preparation_empty_buffer input ctxt s0 k lower after D Un Pn Prep TimeA)as(c & rec & _ & _ & _ & ((A & _) & Stack) & Zero).
pose proof(proj1(proj2 Layout))as Actual;unfold active_child in A,Actual;rewrite Actual in A;injection A as <-.
assert(Active:active_message_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(narrow_message_tables after bs tx msg fence first _ _ Cover Wa)).
destruct(normal_preparation_buffer input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut) Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V & KeepLen & Placed & W).
unfold active_child in Ev,V;rewrite Ev in V;injection V as <-;split;[now rewrite KeepLen|split;[exact Placed|]].
destruct(initialized_preparation_operand_bank input ctxt s0 k lower after D Un Pn Prep TimeA)
as(c & r & _ & Low & _ & (Ac & Cur & _) & base & cap & top & B & L & _ & _ & Side).
unfold active_child in Ac;rewrite Actual in Ac;injection Ac as <-.
assert(Success:evaluate(preparation,after)=(None,post)).
{ apply(reached_system_preparation_succeeded sys after post (path_code _ _ (proj1 M) _ _ System));[eapply reached_child;[eapply reached_child;[exact ChildSite|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact Post]. }
intros r' Cr;rewrite (normal_preparation_keys after post (proj1 Ma) Success),Cur in Cr by auto;injection Cr as <-.
split.
- assert(H:forall i,List.In i [8;16;88;136;232] ->gas_cell post frame i=gas_cell after frame i).
{ intros i I;apply(W r Cur Low);left;exists i;auto. }
exists base,cap;rewrite !H by(cbn;auto 7);auto.
- apply(fresh_beacon_frame after post frame r (beacon_open_packet input ctxt s0 k lower after frame r D Un Pn Prep TimeA Actual Cur)
(mapped_addrs after post Ma (mapped_preserved _ _ _ _ Success Ma)) (beacon_preparation_floor after post Ma Success) (W r Cur Low)).
Qed.
End QcC4.

Module QbYj.
Import QakW Qkp.
Import QfD.
Import Qcd8 Q2B QLC QaP.
Import QY QZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbG.
Import QfA QaK Qai Qcn QaL Qaa Qac QaR QaA QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qbgq Qbgr.
Import QbM Qak Qab Qmn QbS Qer QSY.
Import Qb5B QbX.
Import QcC4 QakV Qnc Qcq.
Import Qjt QqG QwM Qb6 QgT Qp7 QnF Qct Qaq.
Theorem launch_buffer_at_quiet_driver input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell post launch0 launch launched child head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start output_init out ->reached output_init out(function_body guestFn_process_unchecked_system_transaction)sys ->
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock fin ->evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached(function_body guestFn_process_unchecked_system_transaction)sys prepared post ->lower<=clock post ->
caller_path(before_call "frame_start")process_launch_tail launch0 prepared post ->state_frame launch=state_frame launch0 ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail launch ->lower<=clock launch ->
active_child launch child ->quiet_system_message launch child ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) ->
reached process_launch_tail launch driver head ->(forall ev,active_child head ev ->gas_cell head ev 112=gas_cell post child 112) /\driver_stack_placed head /\(forall ev,active_child head ev ->placed_frame_buffer head ev) /\root_operand_placement head /\((forall ev,active_child head ev ->len_aligned head ev) /\beacon_packet_fields head).
Proof.
intros D start U P Out OutSys System Cut Run Prior CellFit Scope PostTime Path Frame0 LaunchIn LTime Active Quiet Actual Head.
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))by(intros p x f args q ls sh Pair R Here E TimeAt Aren;exact(U p x f args q ls sh Pair R Here E ltac:(lia) Aren)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))by(intros tag x sp fp R TimeAt;exact(P tag x sp fp R ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ System Scope)as At.
pose proof(reached_trans _ _ _ _ _ _ System LaunchIn)as Launch.
destruct(snapshot_older_words input ctxt s0 k lower post launch0 D Un Pn At PostTime Path)as(Names & _).
assert(G0:globals launch=globals launch0)by(change(globals(state_frame launch)=globals(state_frame launch0));now rewrite Frame0).
assert(Ev:active_child post child)by(unfold active_child in *;rewrite <-Names,<-G0;exact Active).
destruct(initialized_launch_record input ctxt s0 k lower launch child D Un Pn Launch LTime Active)as(rec & Fr & Cur & Low & Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Empty:empty_word post)by(exact(installed_frame_words input ctxt s0 k _ _ post(strlit "evm_empty") D At ltac:(cbn;auto))).
pose proof(actual_system_prepared_stack input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as Stack.
pose proof(actual_system_prepared_buffer input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as(Zero & Buf & Side).
assert(Ss:buffered_stack post child rec).
{ refine(conj(conj Ev(conj _(conj Empty Stack)))Buf);rewrite <-Names,<-G0;exact Cur. }
pose proof(snapshot_buffered_stack post launch0 child rec (proj1 Ms) Fr Gap Ss Path)as Sl0.
assert(Sl:buffered_stack launch child rec)by(change(buffered_stack(state_frame launch)child rec);rewrite Frame0;exact Sl0).
destruct(launch_driver_older_words input ctxt s0 k lower launch launched child D Un Pn Launch LTime Active Actual)
as(en & mid & v & h & last & ret & En & EnFrame & Body & H & HFrame & _).
assert(h=head).
{ exact(unique_system_driver sys h head (path_code _ _ (proj1 M) _ _ System)(reached_trans _ _ _ _ _ _ LaunchIn H)(reached_trans _ _ _ _ _ _ LaunchIn Head)). }
subst h.
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Launch En))).
assert(Se:buffered_stack en child rec)by(change(buffered_stack(state_frame en)child rec);now rewrite EnFrame).
assert(Qe:quiet_system_message en child)by(change(quiet_system_message(state_frame en)child);now rewrite EnFrame).
pose proof(quiet_start_buffered_stack en mid child rec v Me Fr Gap Se Qe Body)as Sm.
assert(Sh:buffered_stack head child rec)by(change(buffered_stack(state_frame head)child rec);now rewrite HFrame).
split.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold active_child in E,A;rewrite A in E;injection E as <-.
pose proof(proj1 Ss)as(_ & Rp & _).
destruct(before_mark_state _ _ _ _ _ Path)as(z & Snap & Same).
destruct(snapshot_effect post z rec (proj1 Ms) Rp Snap)as(_ & Keep).
pose proof(proj1 Se)as(Ee & Ce & Em & _).
pose proof(proj2(quiet_start_table_words en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)
by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall i,i<=32 ->(child+n2w 112)%w<>(rec+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite O in Eq by lia.
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Outside:handler_outside child rec (child+n2w 112)%w).
{ split;[|apply Away;lia]. intros i I Eq;apply(f_equal w2n)in Eq.
rewrite !O in Eq by(cbn in I;intuition lia);cbn in I;intuition lia. }
unfold gas_cell;rewrite(f_equal (@memory 64 _) HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal (@memory 64 _) EnFrame:memory en=memory launch),(f_equal (@memory 64 _) Frame0:memory launch=memory launch0).
rewrite <-(f_equal fst Same:memory z=memory launch0);apply Keep,Away;lia. }
split.
- exists child,rec;exact(conj Fr(conj Low(conj Gap(proj1 Sh)))).
- split.
+ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold active_child in E,A;rewrite A in E;injection E as <-;exact(proj2 Sh).
+ refine(conj _(conj _ _));swap 1 2.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold active_child in E,A;rewrite A in E;injection E as <-.
exists(n2w 0);split;[|reflexivity].
pose proof(proj1 Se)as(Ee & Ce & Em & _).
assert(Snap:gas_cell launch0 child 32=gas_cell post child 32)
by(exact(snapshot_length post launch0 child rec (proj1 Ms) Fr Gap (proj1(proj2(proj1 Ss))) Path)).
change(gas_cell(state_frame head)child 32=panSem.Word(n2w 0));rewrite HFrame.
change(gas_cell mid child 32=panSem.Word(n2w 0)).
rewrite(quiet_start_length en mid child rec v Me Em Ee Ce Fr Gap Qe Body).
change(gas_cell(state_frame en)child 32=panSem.Word(n2w 0));rewrite EnFrame,Frame0.
exact(eq_trans Snap Zero). }
all:intros ev r E R;
pose proof(proj1 Sh)as(A & C & _ & StackH);
unfold active_child in E,A;rewrite A in E;injection E as <-;rewrite C in R;injection R as <-.
2:{ pose proof(proj1 Ss)as(_ & Rp & _).
destruct(Side rec Rp)as(_ & Packet).
destruct(before_mark_state _ _ _ _ _ Path)as(z & Snap & Same).
destruct(snapshot_effect post z rec (proj1 Ms) Rp Snap)as(G & Keep).
pose proof(proj1 Se)as(Ee & Ce & Em & _).
destruct(quiet_start_table_words en mid child rec v Me Em Ee Ce Fr Gap Qe Body)as(Keys & Protect).
assert(Mh:mapped head)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Launch Head)).
assert(PH:fresh_beacon_packet head child rec).
{ apply(fresh_beacon_frame post head child rec Packet(mapped_addrs post head Ms Mh)).
- intros low (hp & Hp & Bounds);exists hp;split;[|exact Bounds].
rewrite(f_equal (@globals _ _) HFrame:globals head=globals mid),Keys by(unfold startup_table_keys;cbn;auto).
rewrite(f_equal (@globals _ _) EnFrame:globals en=globals launch),G0,<-(f_equal snd Same:globals z=globals launch0),G;exact Hp.
- intros a Where;destruct(fresh_beacon_outside child rec a Fr Gap Where)as(Outside & Avoid & _).
rewrite(f_equal (@memory _ _) HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal (@memory _ _) EnFrame:memory en=memory launch),(f_equal (@memory 64 _) Frame0:memory launch=memory launch0).
rewrite <-(f_equal fst Same:memory z=memory launch0);exact(Keep a Avoid). }
destruct PH as(F & (l & Name & Pl & Cap4) & Loc & Data).
exists l;refine(conj F(conj Pl(conj Name _))).
split.
2:{ split;[exact Cap4|]. intros data Start;pose proof(Data l data Name Start);lia. }
intros a Own;destruct(Loc a Own)as[(i & I & ->)|Rng];[|lia].
assert(i<=232)by(cbn in I;intuition lia).
destruct Fr as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact StackH|].
destruct(driver_initial_cursor start head (proj1 M)(reached_trans _ _ _ _ _ _ Launch Head))as(r0 & R0 & fp & top & Fp & Top & Order).
rewrite C in R0;injection R0 as <-.
pose proof(proj1 Ss)as(_ & Rp & _).
destruct(Side rec Rp)as((base & cap & B & L & Apart) & _).
destruct(before_mark_state _ _ _ _ _ Path)as(z & Snap & Same).
destruct(snapshot_effect post z rec (proj1 Ms) Rp Snap)as(_ & Keep).
pose proof(proj1 Se)as(Ee & Ce & Em & _).
pose proof(proj2(quiet_start_table_words en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
assert(W:forall i,List.In i [8;16;232] ->gas_cell head child i=gas_cell post child i).
{ intros i I;destruct(operand_stack_field_offset child rec (child+n2w i)%w Fr Gap(ex_intro _ i(conj I eq_refl)))as(Outside & High).
unfold gas_cell;rewrite(f_equal (@memory 64 _) HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal (@memory 64 _) EnFrame:memory en=memory launch),(f_equal (@memory 64 _) Frame0:memory launch=memory launch0).
rewrite <-(f_equal fst Same:memory z=memory launch0).
apply Keep;intro Eq;rewrite Eq in High;rewrite frame_slot_offset in High by(pose proof(w2n_lt child);lia);lia. }
exists base,cap,top;rewrite !W by(cbn;auto);exact(conj B(conj L(conj Top(conj(proj2 Order)Apart)))).
Qed.
End QbYj.

Module Qds6.
Import QxF.
Import Qbk Qaw.
Import Qdd.
Import Qba.
Import QaR Qcz.
Import Qaz.
Import QaY.
Import Qfs.
Import Qai QeF QZ QfY QfM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaL Qdz Qah Qcd Qd8 Qem Qch QcN QbB Qbi Qda QU QaP QcK Qck ProtectedGlobal Qbv QbZ Qax.
Open Scope N_scope.

Import Parameters.
Import Qbb Qbr Qe7 Qbm QbJ QeD Qau Qao Qa1 Qag Qaj QQ.
Import Qaa QbH QaV QcA QeA Qfb QcI QdY Qbq Qa0 QG Qa5 Qad Qae Qan QbR.
Import SourceSemantics.
Import Qab Qak QcG QdH Qa3 Qbw Qdn QaJ QaD QcH QZ Qbc QG Qcs.
Import Qdi QdO Qb9.
Local Opaque guestAst guest_table.
Import QdB.
Import lemmas.
Import Qav QY QU Qat Qaj QZ QdU Qdc.
Import QcL QeL QaV Qbr QdW Qbm Qez Qfg Qdb Qfj Qbc Qab Qao Qcp Qag.
Import QfU Qfp QfQ Qfh.
Import Qf1 QeZ.
Import Qf4 QfJ.
Import Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6 Qe0 QfG Qap.
Import Qgb Qgd.
Import QaO Qf7 Qge Qcf.
Import Qgs Qgp Qgq Qfr QaA.
Import Qgt Qgj Qc0 Qf0 QcW Qau.
Import Qgv Qgl QfR QfK QfL Qbu Qb6 QdC QbH Qej Qay Qah.
Import Qgy Qb3 QdX.
Import Qf9 Qfw QbG QgJ Qb0.
Import QgA Qdr Qgm QgG QfV QgI.
Import QgL QgB Qd1 QeI.
Import Qb4 Qgx Qc4 QcR QdN Qac.
Import Qaz QeG.
Import Qev Qa2 Qar Qcb Qd3 QdE Qe3 QaE.
Import Qbj QaS Qcr QcU.
Import QaX QeE QgC QbI Qam.
Import alignment.
Import QbU Qbd QeS Qdu.
Import Qbe QbN Qfl Qb8.
Import Qhn.
Import QfB Qbp QHX QlX Qhp Qm0 Qm1 QDp Qbx.
Import QqR Qsq Qb7 Qdi.
Import QZA QZu QfF Qtb.
Import QZ6 Qq4 QL6 QGP QKn QLA QvX Qcb QcZ QcI.
Import Qk0 QFG Q9U Q2M Qso QbB QmM QuQ Qbi Qd8.
Import QaaX Q07 QeO Qet Qpb QIE.
Import Qa6.
Import QiQ.
Import Qakq.
Import Qb2O Qcau Qox Qvd.
Import QFQ QcaD QhV QbD Qba4 QAE.
Import QckK QgN QPk QbJ.
Import Q9M.
Theorem initialized_preparation_normal input ctxt s0 k sys fin lower bs pl rows n bo arr ret en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->
reached(function_body guestFn_process_unchecked_system_transaction)sys preparation en ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros D start Sys U P Time Run Base Bs Init Floor Lo At.
destruct(returning_system_prepared_meter input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys U P Time Run Base Bs Init Floor Lo)
as(after & last & frame & msg & rec & gas & Visit & Exec & _ & _ & _ & _ & _ & _ & _ & finish & fee & value & (post & Path & _) & _).
assert(C:code sys=guest_table)by(exact(path_code QG.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Sys)).
assert(after=en)by(exact(unique_system_preparation sys after en C Visit At));subst after.
exact(reached_prepared_normal en post (path_code _ _ C _ _ At) Path).
Qed.
End Qds6.

Module Qds7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb0 QT Qb4 Qev Qcb QaR Qai Qbd QJ Qac QeO Qaa QN QG Qkm.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import QeG QeI.
Import Qds6 Q9M.
Theorem beacon_preparation_normal input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->lower<=clock first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
forall fin ret after,
evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
reached(function_body guestFn_process_unchecked_system_transaction)first process_child_tail after ->
exists mid,evaluate(preparation,after)=(None,mid).
Proof.
intros D start At First Frame Cut U P.
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
destruct(first_beacon_table_groups input ctxt s0 k first lower D Root Cut U P)
as(b0 & f0 & hdr & bo & arr & pl & rows & n & bs & At0 & _ & Frame0 & _ & J0 & Input & KeyEnd & Head & I0 & B0).
assert(b0=b)by exact(unique_beacon_call_state start b0 b (evaluate_decls_functions _ guestAst s0 D) At0 At);subst b0.
assert(F:state_frame first=state_frame f0)by congruence.
assert(Journal:journal_output_state first bo arr(n2w 0)).
{ change(journal_output_state(state_frame first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:initial_block_tables first bs).
{ change(initial_block_tables(state_frame first)bs);rewrite F;exact I0. }
assert(Builder:installed_builder_regions first(w2n arr+128)).
{ change(installed_builder_regions(state_frame first)(w2n arr+128));rewrite F;exact B0. }
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
intros fin ret after Run Time Visit.
pose proof Input as(_ & Bs & Lo & Fit & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
exact(initialized_preparation_normal input ctxt s0 k first fin lower bs pl rows n bo arr ret after
D Root U P Time Run ltac:(lia) B Group Floor KeyLo (reached_trans _ _ _ _ _ _ Visit(child_tail_preparation_site after))).
Qed.
End Qds7.

Module Qds8.
Import QkC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qa4b QaUD Qbiv QaIF QbX QdK QbN Qas QxF Qet QeO Qfa Qh7 QAE Qaav Q68 Q8j QY Qbz Qca QbB Qbi QaR Qa6 QbG Qai QaA Qac QaY Qak QU QN QT QJ Qaf QQ QG Qab Qaa Qa9o Qa9p QbeE QbeF QaK Qav Qbs QHT Qaw Qco Qbn Qx2 QXO Qa1F QpB QaD QiQ QtW QhK Qjq QZ.
Import QoF.
Open Scope N_scope.
Import Qbtl.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qbgp.
Import Qbwf.
Import QbQ2 Qar7 QayC QayN QazC QaoR QaAH QaEk QaFR QaHp QaJp QawZ QaHZ QavQ QaJ3 QaP6 QaSH QaWz QaXV Qazg QazB QaZk Qa3f Qa5T Qa5U Qa7d Qa8p Qa9V QbbD QbgS Qbtk QbSh QaTP Qa0F QaY0 QaO0 QaZi QaZj Qa0G.

 

Import Qam.

 
Import QcBC QbXY Q4c Q0N.
Theorem returning_system_catalog_preparation_outcome_tx_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,
empty_rollback_fields after tx log address /\fresh_keep_h sys after tx /\
has_word after(strlit "msg")msg /\message_warm_order after msg /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\
(forall a,contained_word tx 72 a ->memory before a=memory tailfin a) /\
(journal_child_exit false after after tailfin (ValWord child) /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached process_child_tail after prepared launch /\launch_rollback_seed launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ code_value,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached process_child_tail after dispatch_body dispatch /\
withdrawal_catalog_before_pair dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot dispatch msg 152 first /\
reached dispatch_body dispatch after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised val,end_) /\
state_frame ended=state_frame end_ /\state_frame finish=state_frame ended /\
journal_child_exit raised after finish tailfin (ValWord child) /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\leaf_table_slot post msg 152 first /\
message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
dispatch_catalog_after_address_copy_pair post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before_pair finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\launch_rollback_seed launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before_pair tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
message_warm_order tailfin msg /\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun (tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before_pair returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop).
destruct(preparation_catalog_from_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit
(returning_system_catalog_at_reserved_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address & AF & TA & MsgA & WarmA & Journal & A & T & B & OutWord & R & Ef & Cl & Target & Lo & Hi & Op & Saved & Geo & (mid & returned & Mid & Frame & Result & Keep & Fit & Span96) & Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj Fit(conj Span96(conj _ (conj _ Cases)))))))))))))))))).
2:{ intros a0 A0;change(memory(state_frame before)a0=memory(state_frame tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0). }
intro Layout.
destruct(catalog_message_before_at_frame_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor _ (w2n fence) tailfin mid Mid Layout)as(Tables & Catalog).
exact(catalog_message_before_at_frame_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor _ (w2n fence) returned before Frame(Result Tables Catalog)).
Qed.
End Qds8.

Module Qds9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb0 QY QT QU QaR Qai Qaf QJ Qac QeO Qaa QN Qar QG QPk.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import Q5W QczQ QPk Q9M.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Theorem beacon_prepared_access input ctxt s0 k b sys fin lower rv after msg post:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b body sys ->state_frame sys=state_frame b ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys process_child_tail after ->has_word after(strlit "msg")msg ->
reached process_child_tail after prepared post ->
gas_cell post msg 152=gas_cell after msg 152 /\gas_cell post msg 160=gas_cell after msg 160.
Proof.
intros D start At Entry Frame U P Ord SysRun After Msg Path.
pose proof(evaluate_clock _ _ _ _ SysRun)as Clock.
destruct(beacon_rows_at_entry input ctxt s0 k b sys lower D At Entry Frame ltac:(lia) U P)
as(bo & arr & pl & rows & n & bs & Input & Journal & Rows).
destruct(Rows fin rv SysRun Ord)as(en & last & child & m & te & before & returned & out & tx & log & builder & operand & InitialGas & Credit & Target & CodeAtOpen & Test & Site & Run & (Ch & Name) & Layout & Packet & Link & Empty & (Order & Floor) & Block & (fence & first & G & Ix & hp & other & Hp & Linked & Links & (a & z & Both & LA & LB) & Sa & Sb) & (Inputs & Handle) & Inc).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as Sys.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Sys)as C.
assert(en=after)by(eapply unique_system_preparation;[exact C|eapply reached_trans;[exact Site|apply child_tail_preparation_site]|eapply reached_trans;[exact After|apply child_tail_preparation_site]]).
subst en;unfold has_word in Name,Msg;rewrite Msg in Name;injection Name as <-.
destruct(reached_prepared_normal after post (path_code _ _ C _ _ After)Path)as(mid & Prep).
assert(Mid:reached process_child_tail after prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared mid). eapply reached_child;[|exact(seq_right_run _ _ _ _ Prep)].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(mid=post)by(exact(unique_system_prepared sys mid post C (reached_trans _ _ _ _ _ _ After Mid)(reached_trans _ _ _ _ _ _ After Path)));subst mid.
destruct Both as(A & B & Bytes & _ & Ta & Tz & _).
destruct Links as(La & Lz);rewrite La in A;rewrite Lz in B.
destruct Linked as(x & y & RowsM & _).
inversion RowsM as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rz End];subst.
destruct Ra as((_ & Wa) & _),Rz as((_ & Wz) & _).
change(gas_cell after msg 152=Word(table_address x))in Wa.
change(gas_cell after msg 160=Word(table_address y))in Wz.
assert(Wa':gas_cell after msg 152=Word(table_address a)).
{ rewrite A;change(gas_cell after msg 152=Word(theWord(gas_cell after msg 152)));rewrite Wa;reflexivity. }
assert(Wz':gas_cell after msg 160=Word(table_address z)).
{ rewrite B;change(gas_cell after msg 160=Word(theWord(gas_cell after msg 160)));rewrite Wz;reflexivity. }
assert(Time:lower<=clock(snd(evaluate(body,sys))))by(rewrite SysRun;exact Ord).
destruct(prep_prefix_access_tables 152 (or_introl eq_refl) input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp a D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Ta Wa' Hp ltac:(intros;lia) Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepA & _).
destruct(prep_prefix_access_tables 160 (or_intror eq_refl) input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp z D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Tz Wz' Hp ltac:(discriminate) Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepZ & _).
exact(conj(eq_trans KeepA(eq_sym Wa'))(eq_trans KeepZ(eq_sym Wz'))).
Qed.
End Qds9.

Module Qcea.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QY Qcg QIL Qco Qam QZ QaX Qeh Qbe Qxt QaS Qa2 Qar QaJ Qdn Qae Qg7.
Import ListNotations.
Open Scope N_scope.

Definition initial_mark_links {F}(head:state 64 F)tx:Prop:=
linked_transaction_field head tx(Build_record_table 24 52 56 32) /\
linked_transaction_field head tx(Build_record_table 56 20 24 8).

Lemma initial_marks_from_records {F}(mid head:state 64 F)bs tx msg fence first owns lo hi:
records_in_order mid tx lo hi tx_rows ->
message_tables_owning head bs tx msg fence first owns ->
(forall j,List.In j[24;56] ->gas_cell head tx j=gas_cell mid tx j) ->
(forall j tab,List.In j[24;56] ->gas_cell mid tx j=panSem.Word tab ->
w2n tab+88<=scratchStart ->gas_cell head tab 56=gas_cell mid tab 56) ->
initial_mark_links head tx.
Proof.
intros Init (hp & old & fresh & warm & Ptr & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _) Slot Header.
change(w2n heap_limit)with scratchStart in Limit.
assert(Find:forall r,List.In r tx_rows ->List.In(record_offset r)[24;56] ->
linked_transaction_field head tx r).
{ intros r Mem Off.
destruct(records_rows_empty mid tx _ _ _ Init r Mem)as(tab & Before & Empty).
destruct(row_binding_member head tx _ fresh r Tx Mem)as(xs & q & ys & Eq & ((_ & Field) & _)).
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Group q Member))as(Base & Width & Stride & Contents).
assert(Seg:instance_segments q(table_address q)88)by(left;split;reflexivity).
destruct(table_contents_segments head hp _ _ _ _ Contents Base Stride _ _ Seg)as(_ & _ & End).
exists hp,q;split;[exact Ptr|split;[exact Field|split]].
- exact(conj Base(conj Width(conj Stride(fresh_contents_reusable _ _ _ _ _ _ Contents)))).
- left;rewrite Slot,Before in Field by exact Off;injection Field as EqTab;subst tab.
unfold root_known_empty;rewrite(Header _ _ Off Before ltac:(lia));exact Empty. }
split;apply Find;cbn[tx_rows List.In record_offset];tauto.
Qed.
End Qcea.

Module Qceb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QJ Qaf.
Import Qah Qax QSY Qaya Qgf QcB QeO QaR Qbr.
Open Scope N_scope.

Local Opaque guest_table guestAst evaluate.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

 
Fixpoint mentions(f:funname)(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>mentions f a || mentions f b
|While _ b|Dec _ _ _ b=>mentions f b
|DecCall _ _ g _ b=>bool_decide(g=f) || mentions f b
|Call k g _=>bool_decide(g=f) || match k with Some(_,Some(_,(_,b)))=>mentions f b |_=>false end
|_=>false end.
Definition ts_allow:=outside_names(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"validate_transaction";"verify_stateless_new_payload"]).
Definition frames_allow:=outside_names(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";
"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"]).
Example ts_checks:
forallb(Qah.entry_ok(strlit "ts")ts_allow)(functions guestAst)=true /\
keeps_key(strlit "ts")ts_allow sys_rest=true /\keeps_key(strlit "ts")ts_allow process_child_tail=true /\
excludes_site driver_mark outside_driver QcB.fresh_tx_call=true /\
forallb(excluded_entry(mentions(strlit "run_frames"))frames_allow)(functions guestAst)=true /\
excludes_site(mentions(strlit "run_frames"))frames_allow QcB.fresh_tx_call=true /\
mentions(strlit "run_frames")process_child_tail=true /\mentions(strlit "run_frames")body=false /\
driver_mark driver=true /\driver_mark body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma ts_kept_after_fresh {F}(first mid u:state 64 F)q:
code first=guest_table ->evaluate(QcB.fresh_tx_call,first)=(None,mid) ->reached body first q u ->
(driver_mark q=true /\driver_mark body=false \/mentions(strlit "run_frames")q=true /\mentions(strlit "run_frames")body=false) ->
reached sys_rest mid q u /\FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R Mark.
destruct ts_checks as(Closed & Rest & _ & FreshD & ClosedF & FreshF & _).
assert(Cm:code mid=guest_table).
{ refine(path_code _ _ C _ _ (_:reached(Seq QcB.fresh_tx_call sys_rest)first sys_rest mid)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
rewrite sys_shape in R.
destruct(rs_seq _ _ _ _ _ R)as[(Eq & _)|[Inside|(m & Em & Rr)]].
- exfalso;rewrite Eq,<-sys_shape in Mark;destruct Mark as[(A & B)|(A & B)];congruence.
- exfalso;destruct Mark as[(A & _)|(A & _)].
+ pose proof(excluded_reach driver_mark outside_driver(proj1 driver_unique_tables)_ first q u C FreshD Inside);congruence.
+ pose proof(excluded_reach(mentions(strlit "run_frames"))frames_allow ClosedF _ first q u C FreshF Inside);congruence.
- rewrite Fresh in Em;injection Em as <-.
split;[exact Rr|exact(proj2(reached_keeps_key(strlit "ts")ts_allow Closed sys_rest mid q u Cm Rest Rr))].
Qed.
Corollary ts_kept_at_driver {F}(first mid head:state 64 F):
code first=guest_table ->evaluate(QcB.fresh_tx_call,first)=(None,mid) ->reached body first driver head ->
FLOOKUP(globals head)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R;destruct ts_checks as(_ & _ & _ & _ & _ & _ & _ & _ & Dm & Db).
exact(proj2(ts_kept_after_fresh first mid head driver C Fresh R(or_introl(conj Dm Db)))).
Qed.
End Qceb.

Module Qdta.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import QY Qcea.
Import ListNotations.
Open Scope N_scope.

Import string.
Import mlstring.
Import Parameters.
Import Qae.
Import Qco Qgo QZ QqE Qam.
Import Ast.
Import Qaya QaA QXe QcB Qceb Qbtl QQ Qaf QG QJ QN QT.
Import QaR QkC.
Local Opaque guest_table guestAst evaluate.
Theorem head_order_from_prepared {F}(start sys fin after prepared_state head:state 64 F) rv bs tx msg fence first owns:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->
reached (function_body guestFn_process_unchecked_system_transaction)sys driver head ->
message_tables_owning head bs tx msg fence first owns ->
fresh_keep_h sys prepared_state tx ->
(forall a,w2n a+8<=scratchStart ->memory head a=memory prepared_state a) ->
message_warm_order after msg ->
gas_cell prepared_state msg 152=gas_cell after msg 152 /\gas_cell prepared_state msg 160=gas_cell after msg 160 ->
(message_warm_order head msg /\transaction_fields_after_record head tx) /\initial_mark_links head tx.
Proof.
intros M Base Sys Run Driver Tables K Low Warm (A & B).
pose proof(path_code _ _ (proj1 M) _ _ Sys)as C.
rewrite sys_shape in Run,Sys.
destruct(returning_sequence QcB.fresh_tx_call sys_rest sys fin rv eq_refl Run)as(mid & Fresh & _).
assert(Visit:reached QG.entry_call start QcB.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|apply seq_left_run]. }
destruct(returning_fresh_transaction_fields_after_record start sys mid M Base Visit Fresh)as(tx0 & Ts & Fields).
pose proof Tables as(hp & _ & _ & _ & _ & _ & High & _ & Tx & Fence & Msg & Bound & _ & T & _).
rewrite(ts_kept_at_driver sys mid head C Fresh Driver),Ts in T;injection T as <-.
change(w2n heap_limit)with scratchStart in High.
assert(Fit:scratchStart<dimword 64)by(vm_compute;reflexivity).
split.
2:{ destruct(reached_fresh_tx_records start sys mid M Base Visit Fresh)as(base & stop & Slot & _ & _ & _ & Init).
rewrite Ts in Slot;injection Slot as <-.
refine(initial_marks_from_records mid head bs tx0 msg fence first owns _ _ Init Tables _ _).
- intros j I;assert(J:j<=56)by(cbn[List.In]in I;lia).
unfold gas_cell;rewrite Low by(rewrite frame_slot_offset by lia;lia).
apply(K mid Fresh);left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
- intros j tab I Cell End.
unfold gas_cell;rewrite Low by(rewrite frame_slot_offset by lia;lia).
apply(K mid Fresh);right;exists j,tab;split;[cbn[List.In]in I|-*;tauto|split;[exact Cell|]].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
split.
- apply(message_warm_order_frame prepared_state head msg ltac:(lia));[intros a [_ End];apply Low;lia|].
change(w2n msg+176<=w2n(theWord(gas_cell prepared_state msg 152)) /\w2n(theWord(gas_cell prepared_state msg 152))+88<=w2n(theWord(gas_cell prepared_state msg 160))).
rewrite A,B;exact Warm.
- apply(transaction_field_floor_frame mid head tx0 Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;rewrite Low by(rewrite frame_slot_offset by lia;lia).
apply(K mid Fresh);left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
End Qdta.

Module Qdtb.
Import Qa4.
Import QbO Qpx QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qer Qdw QX9 QaT Qbf Qaq QQ Qct Qlp Q2Q Q2R QHu Qqn Q22 Qae Qad Qbk Qaa Qan Qaw QY Qac.
Import Qa0k QalK QG QJ Qab QaQ Qhg QaH Qby.
Open Scope N_scope.
Import Qa9s Qxl Qea Qel QdZ QZ QbC Qag.
Import RegisteredStackPhrase QaF QaN QvO Qee QYC Qeg QaT QeN Qqr.
Import Qah.
Import Ast.
Import QN QT.
Import Qff.
Local Opaque evaluate guest_table dispatcher guestAst.
Import QGv QZY QaE QiL Qel Qiv Qas QeH.
Import QQf Qht QaW Qbt QeN Qec QY QU Qaf.
Import QaMA QbkI QQF ProtectedGlobal.
Import Qbwo QbMf QbsK Qr7 QbzH Qa9t QjH QgU QaRz Qb1 QbF QbA QcY QaR Qbf QhS.
Import panLang.
Import QG QT QN QQ QbM QY Qet Qdd Qpb QaK Qcn QaR QJ Qaf Qaa QhW QbF QdF QaF QaN QbA Qca Qbz Qlt QBv Qac QaA Qau Qao QU.
Import Qaw.
Import Qld QaT Qht Qea Qaq QZ Qab Qmq QcY Qbf QiR QaB QDZ Qag QbO QdZ.
Import Qct Qlp Q2Q Q2R Qae Qad Qel.
Import QHu Qqn Q22 Qx9.
Import QKt Qaj QOz Qug Q6u Q6d.
Import QrS.
Import QbHB Qbwn QAR QpN QuD Qbif QbD.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import QpT.
Import QaM.
Import QbR.
Import asm.
Import Ql5 Qc2.
Import QDV QcC.
Import QDO QG.
Import Ql1 QrP QET.
Import QjM Qan QlD.
Import QiO QEP QY.
Import Q0X Qbp Qao.
Import QcX Qaj.

Import QeN QeV Qbf QcY Qec QbF QmZ Qbc Qaa.
Import QaN QL2 Qaaq Qac QaT QaF QeW Qag.
Import QGy.
Import Qno QjH Qkd QaO Qcm Qah Qau.
Import Qpj QaZ QbQ Qba QgU QaB QBT.
Import QaVw QbRh Qur QDZ Qer QDw.
Import QbHF Q4g Qa9t.
Import QaMA Qbwo Qre QaEj.
Import Qhk Qyp Qju QhN Qax QgR Qcf QaP QBk Qbi QbK.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb5 QaW Qbo QbO Qdd QhJ QaG Qmv Qaq.
Import QZ QY QaK QhQ Qec QaR QaT Qbf QJ Qac QiH Qaw.
Import Qco Qbk QQ Qah ProtectedGlobal Qad Qae Qaa QeH Qjn Qee QbM.
Import Qff QaF QaN Qaj QeK Qiu Qa4 QiA QiG Qeg.
Import Qgc Qea Qel Qao Qbt Qan Qbg Qa6 Qab QhF Qe5 Qaf.
Import QdZ Qiv QbC Qag Qir QiU QdP Qht Qbl Qna Qnp PlacedSites.
Import Qp1 QnU QoM Qg1 Qmy Qd7 Qa8 Qc7 Qbz QpZ RunInvCont QoL.
Import QeT QmG SiteEm QoZ Qo1 Qo3 Qp8 Qig Qgf.
Import Qon Qpn Qkq Qn6 Qo6 QoI QiE Qiz QiP Qj0 QcO Qo7.
Import QlW HandlerFam3 QoV CoreSites2 QoE Qo2 QkI Qne QlQ Qjq CoreSites3.
Import Qnn QhG Qa9 QiK Qpf Qay Qat QbP QoQ Qcj Qbq Qa7.
Import Qpe Qmb Qlk Qol QhH QnP QgV Qn1 QdS QkR Qlr QjR.
Import Qpw QoO QeJ QdG Qa1 Qph QjB QaU QaA Qdy QoD QkS.
Import Qtu QtB Qlh Qx4 Qvh QbB QyF QcK Qcd QbR QG Qck.
Import Qcv Qf2 QA0 Qw5 QAD QAQ Qso QcZ QAT QBj Qs4.
Import QrU Qtg Qfd Qcs QuF Qf8 QfZ QbG Qh2 Qw9.
Import Qv2 Qwj QwH Qsw Qqf Qba QqZ Qqm Qd8 Qap.
Import QaV Qak QaO QbY Qbb QpL Qbc Qoh Qpq QbS QbT QcH.
Import Qg9 Qdj QmA Qda Qot Qem QtA Qkr Qcc Qwp Qdz.
Import QxM Qai Qnl Qid QfH QcN QeD Qxm QjM QbJ.
Import QwT QeX Qes Qbm QgN QaH Qf3 Qrn QqD Qwy Qch QjG.
Import QAF Qyn QAN Qno Qau Qpk QsU Qwh Qhc Qxj.
Import Qx1 QAn Qbp Qdf Qdk QhS Qcu Qoe QlI QaM Qc6 QlU.
Import QkE Qhb Qca QnJ Qfc Qcm QtT Qq3 Qsr Qp0 Qss.
Import Qw1 Qkn QnY QnW Qu9 QxR Qw2 Qx7 Qhe Qxi QdR QqQ.
Import Quv Qv3 QxS Qzs QoB QzO LowCells QzR QzS Qzt Qzw Qi7.
Import QbE QyU QAg QyV Qh5 QuL QAC Qav QcI.
Import QdY QA9 QA1 QAh QAB QmM Qlc QyW QBi QBh QcB.
Import Qd3 Qbd QbN QbU Qas Qaz Qh4 Qbx Qey Qkz QaY QfB.
Import QAi Qx8 Qb7 QqA Qds QfI Qcb Qbr Qbv Qou Qn2 Qt2.
Import QvE Qog Qmk QwU Qyc QdK Qn3 QnV Qdq Qde Qcw QgF.
Import Qd9 QtO Qdu Qwb Qhy QpH Qvm Qlq Qbe Qam Qhn QaS.
Import Qa3 QaJ Qa2 QvZ QrG QwN Qar QaD QbI QA5 Qfs QeF.
Import QfY QfM QaL QbZ Qe7 QbH QcA QeA Qfb Qa0 Qa5 QcG.
Import QdH Qbw Qdn Qdi QdO Qb9 QdB QdU Qdc QcL QeL.
Import QdW Qez Qfg Qdb Qfj Qcp QdX QfU Qfp QfQ QfG Qfh.
Import Qf1 QeZ Qf4 QfJ Qf5 QfW QfN Qf6 QfX Qfu QfC Qd6.
Import Qe0 Qgb Qgd Qf7 Qge Qgs Qgp Qgq Qfr Qej Qgt Qgj.
Import Qc0 Qf0 QcW Qgv Qgl QfR QfK QfL Qbu Qb6 QdC Qgy.
Import Qb3 Qf9 Qfw QgJ Qb0 QgA Qdr Qgm QgG QfV QgI QgL.
Import QgB Qd1 QeI Qb4 Qgx Qc4 QcR QdN QeG Qev QdE Qe3.
Import QaE Qbj Qcr QcU QaX QeE QgC QeS Qfl Qb8 Qiq Qe6.
Import QcC Qc2 Qe4 Qfk Qic QfF QjK QcJ QqI QbQ QA6 Qlf.
Import QAG Qq4.
Import QkO.
Import panProps.
Import words alignment.
Import QA4 QBK QB0 QBG QCL QDe.
Import QCg QCR QvU QCT QDf QCU QDq.
Import QkX QDA Qpp QCS QDd QDl.
Import QnD QCI QCH QDc Qjl QkA QiV QbW Qkl Qdv QBF.
Import QeU Qk5 QgW QdT Qho QaB QjL Qiw Qip Qkx Qhm.
Import Qk4 QgS Qla QjP Qjc Qjk Qg6 QcE Qg8 QeC Qgg.
Import Qkh Qi3 QlK Qky QaI Qe2 QdQ Qk6 QaC Qma Qmx.
Import QaZ QdV Qci Qll QjI Qji Qeu Ql6 QlZ Qlb Qmm.
Import Qml Qm3 Qmp Qmu Qmr QhM QmR Qme Qj5 Qek Qmt QlP.
Import QhD Qk8 QlC QmJ Ql3 QjY Qmj QnC QlL Qnu QnK.
Import QnL QnQ QmV QkY Qij Qis Qkt Qjh Qjs Ql1 QtL QlD.
Import Qio Qsu QsD QgY QbF Qs8 Qsv QtM Qus Qu0.
Import QBP QBU QrW QB8 QlS QBY QCr QDm QlH QhW QCX QDy.
Import Qkd Qcn QeV Qcl QgT QeW Qcy Qcz QkT QbD Qfi.
Import QgQ Qls Qm5 Qnf Qh0 QcD Qk7 Qja QeY QoU Qn9 Qve.
Import Qm1 Qm0 Qnv Qhp Qrw Qr0 QpT QdL Qeo Qqp Qpo.
Import QDQ QDK.
Import QC7 QtH Qts QDr QDz Qlw QCu QB1 Qmo QDs QmX.
Import QhR QkZ Qsx QuK QlM.
Import QDR Qlv.
Import Parameters SourceSemantics.
Import option.
Import QCY Qo8 QCn Qc8 QBw QBd QAI QzN QtN QAX QoH QlB.
Import Qbs QyK Qu4 QuA QBc Qce QsG QCW Qje Qlj Qt7 Qq2.
Import Qvy QzJ QCG QC4 QsP QsC.
Import Qr6 Qyf QCF QdH QcW QmX Qbb QhR Qlv QDS.
Import QhX QfS Qjd Qga QjF Qj7 Qj8 QhE Qe9 Qcg.
Import QcF QcV Qie Qft QhO Qg5 QeQ Qj9 Qg4 QjO Qkg Qeb.
Import Qgi QiN QjN Qki Qkj QjQ Qei Qe8 QcT.
Import Qdt QkU QdA QiW QfT Qh9 QjW QkG Qjx Qib Qjo QhP.
Import Qg7 Qln QmP QkQ Qj4 Qrf QjE Qqv Qjb Qoi QiM.
Import Qun Qpv QwL QwY QwZ Qw4 QwF Qww QDY.
Import Qnr Qq0 Qc0.
Import QsX Qsi QrM QpK.
Import Qzx QD5.
Import QDL Qm8 Ql0 QnN Qjj QDB LinRel Qxx QvK Qw6 Qyd LinDom.
Import QyE QzF QDt.
Import QEk QuE Qsm QBy Qlw.
Import ZArith.
Import QsJ QiS Qrk Qyx QyG QwO Qzk QAo QAV QjZ QqN Qya.
Import QeM Qnd QrX Qvj QCM QBR RmdEffect ShaEffect.
Import QEl.
Import QD6 QCP Qlv Qnr Qq0 Qc0 Qpp.
Import Qvl QyA Qyh Ql4 QCK QDF QmT Qwl Qqh Qy6 Qob.
Import Qpz QyO QyH QDg QBe QC6 Qyy QDG QC5 QDH Qy7.
Import QD2 QB7 QqF QAP QD0 Qud QDJ QDk QEm.
Import Qod Qut QEd QEo QCZ QED Qyt QEL Qp2 QEp.
Import Qo8 Qhk Qlh QjR Qcj Qa7 Qdy QoB.
Import QcF QlF Qoa Qjp QjT QcV Qad QaD Qi6 QgE QdA Qdt QY.
Import Qdj QmA QaW Qax Qbo QcO.
Import Classical.

Import QJ Qan QU Quy Qae Qat Qa1 Qhl QcS Qbp QlH QdS Qod Qdy Qcj Qjj.

Import QbT QlM QeJ QdG Qap.
Import QnR QeK QhH QkR QjB Qaj QhG Qbl.
Import QxT QEr Qa3.
Import QBz QAu Qvv Qc5 QbE Qaq Qjq Qax Qbi QB2 QN Qa6 Qbv QaE.
Import QCh QwC QzU QDI QzP QvB Qau Qgh Qpt Qoy Qa9 Quj Qqq.
Import QsY Qxc QwS Qsj Qp2 Qc8 Qlu Qas Qg0.
Import QF8 QBx QFB Qa7 QaB QcM QCA QCt QCQ Qab QBg Qrt.
Import QxU Qac.
Import Qar Qbn QbU Qbd Qbh.
Import QaQ QbL Qb2.
Import QEM.
Import QCz Qbx QiM QaH.
Import Qhr QyX QA8 QxA QfE Qbb Qah QuV QFC QqW QQ QaA QwR.
Import QFx.
Import Qto QAc QsM Qke.
Import QGo.

Import Qa2 QaD Qd4 Qh6.
Import QyD.
Import QDu QxY QlT.


Import QFq QGQ Qbe.
Import QHf.
Import QHv QEe QCl.
Import QtD QAw.
Import QHU.
Import QAp QHb Qjz.
Import QFE Qfx QlN.
Import QHc QHV QBQ Qag.
Import QHj Qi4 Qlz Qia QaG.
Import QII.
Import Qdn QaJ Qb9 QaS Qpv.
Import QIL Qv6 QDh Qn4 Qdh.
Import QkA QuM QGc QiL.
Import QHZ QGv QHF QIZ QKR QbsE QAj Qxp QwI Qwe QoW QgU.
Import QaRz QI6 QHB QGX QAZ Qhw Qy5 QanA QAt Qam QoG QZ Qbk.
Import Qr7.
Import QQf QZY Qahd.
Import Qre QaEj Qcye Qb3m Q4g.

Import FlooredDriverReturn QbHH Q4c Qa1J Qaw.

 
Theorem seeded_driver_source {F}(head last tailfin:state 64 F)rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo lower:
let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in
mapped head ->active_message_tables head bs pl rows n bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n bs+80<=w2n log ->
launch_rollback_seed head tx log address ->
(forall a b,reached driver head frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,b) ->
~rollback_priced_dispatch a ->P a ->P b) ->
(forall a ep fin,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached frame_finish_select a child_arm ep ->P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->state_frame tailfin=state_frame last ->
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin.
Proof.
intros P M Tables Low Fit Before Seed Other Child Run Time Exit.
destruct(seed_rollback_live_w head bs pl rows n bo arr tx floor log kbuf address builder msg fence first Tables Low Fit Seed)
as(hp & os & fs & ws & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
assert(Start:P head).
{ exists nil;split;[|apply pointer_floor_nil].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]]. }
destruct Seed as(_ & Addr & After & _).
assert(Log:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;right;right;right;left;right;split;reflexivity. }
unfold sourceBase in Low.
destruct(floored_driver_return bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
ltac:(lia) Addr ltac:(lia) Log Before After head last rv lower M Start Other Child Run Time)as[H|(ep & fin & Me & Pe & Eval & Fr)].
- left;exact(floored_live_frame last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit H).
- right;exists ep,fin;exact(conj Me(conj Pe(conj Eval(eq_trans Exit Fr)))).
Qed.
End Qdtb.

Module Qdtc.
Import Qaw.
Import QaR.
Import QaY.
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
Open Scope N_scope.

Import Parameters.
Import Qao QQ.
Import Qaa QG.
Import SourceSemantics.
Import Qab Qak QG.
Local Opaque guestAst guest_table.
Import lemmas.
Import QU.
Import Qab Qao.
Import QaA.
Import Qac.
Import alignment.



Import QbM Qjt Qmn QfA Qbx Qcn QaR QbS QaK.
Import QbHH Q4c Qdtb Qre QaVw Qbf QaT QjH Qur Qbz Qca.
 
Import QavQ QaZi QaoR Qco QXO Qas Qaw.
Theorem quiet_launch_source input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor (owns:word 64->N->Prop) msg fence first address lo tailfin:
let P:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start(lower+1) ->saved_pair_words QG.entry_call start(lower+1) ->
reached QG.entry_call start process_launch_tail s ->lower<=clock s ->active_child s child ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)s ->
evaluate(process_launch_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
quiet_system_message s child ->launch_rollback_seed s tx log address ->
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->lower<=clock t ->state_frame tailfin=state_frame t ->
exists head last out,reached process_launch_tail s driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\
state_frame tailfin=state_frame last /\launch_rollback_seed head tx log address /\
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head /\
(forall a,w2n a+8<=scratchStart ->memory head a=memory s a) /\
((forall a b,reached driver head frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,b) ->
~rollback_priced_dispatch a ->P a ->P b) ->
(forall a ep fin,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached frame_finish_select a child_arm ep ->P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin).
Proof.
intros P D start U Saved Site Time Ev Cover Catalog Run Quiet Seed Low Before Cut Back.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(initialized_launch_record input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec & Fr & Cur & Floor & Gap).
destruct(returning_sequence start_call driver_tail s t _ eq_refl Run)as(next & Call & Tail).
destruct(returning_local_call s next None _ _ Call)as(p & ls & sh & rv & mid & Ent & Body & End & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:reached process_launch_tail s (function_body guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached process_launch_tail s driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:state_frame t=state_frame back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-;reflexivity|discriminate Ret]).
assert(EmptyE:empty_word en)by(exact(installed_frame_words input ctxt s0 k QG.entry_call (function_body guestFn_frame_start)en(strlit "evm_empty") D (reached_trans _ _ _ _ _ _ Site Ren) ltac:(cbn;auto))).
assert(In:state_frame en=state_frame s)by reflexivity.
pose proof(@catalog_message_before_at_frame_pair _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(w2n fence) s en In Catalog)as Beg.
pose proof(quiet_start_retains_owned_catalog_pair en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Ms EmptyE Ev Cur Fr Floor Gap Quiet (proj1 Beg)(proj2 Beg) Body)as Started.
assert(AtHead:state_frame head=state_frame mid)by exact End.
pose proof(@catalog_message_before_at_frame_pair _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(w2n fence) mid head AtHead Started)as Joint.
pose proof(narrow_message_tables head bs tx msg fence first owns _ Cover(proj1 Joint))as Tables.
assert(Empty:empty_word s)by exact(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite<-(proj2 Ms);apply(scalar_frame_access s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(launch_seed_head s next head child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.
pose proof(reached_return_time _ _ _ _ Rhead)as Bound;rewrite Run,Dr in Bound;cbn[snd]in Bound.
pose proof(eq_trans Back(eq_trans Last Exit))as Final.
exists head,last,out;split;[exact Rhead|split;[exact Dr|split;[exact Final|split;[exact HeadSeed|]]]].
split;[exact Joint|]. split.
- exact(proj1(Q7K.launch_start_low s next child rec Ms Ev Cur Floor Gap Cells Empty(or_introl Quiet)Call)).
-
intros Other Child;exact(seeded_driver_source head last tailfin out bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo lower
(path_mapped _ _ _ _ Ms Rhead)Tables Low (N.le_refl _)Before HeadSeed Other Child Dr ltac:(lia) Final).
Qed.
End Qdtc.

Module Qb5C.
Import Qkp.
Import Q2B.
Import Qp7.
Import QbYj Qcq.
Import Qds7 Qds8.
Import Qds9 Qdta Qgo Qak Qav.
Import QkC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qbn Qco Qaav Qas QfA Qcn QbHs Qmn Qai QbG QaY QbB QeO QY QaR QU Qjq QaK Qaa Qac QN QT Qaf QJ QQ QG.
Import QoF.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import QaoR QavQ.
 

Import Qam.
 
Import Qbtl QbHs QaR Qcn.
Import Q4c Q0N QXO QawZ Qbs.
Import Qbn2 Qdtc Q1C Qjr Qre Qbf QaT Qur QjH QaVw Qb0.
 
Import QaL QaZj Qer.
Import Qcea.
Theorem first_beacon_seed_cases input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site beacon ->
reached beacon_call_site beacon body sys ->state_frame sys=state_frame beacon ->
reached QG.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,
empty_rollback_fields after tx log address /\fresh_keep_h sys after tx /\
has_word after(strlit "msg")msg /\message_warm_order after msg /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
has_word sys(strlit "target")target /\system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\
(forall a,contained_word tx 72 a ->memory before a=memory tailfin a) /\
(exists launch launched head final ret,
reached process_child_tail after process_launch_tail launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\
quiet_system_message launch child /\active_child launch child /\message_tables_owning launch bs tx msg fence first owns /\
reached process_launch_tail launch driver head /\evaluate(driver,head)=(Some(panSem.Return ret),final) /\
state_frame tailfin=state_frame final /\launch_rollback_seed head tx log address /\
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head /\(driver_stack_placed head /\(forall ev,active_child head ev ->placed_frame_buffer head ev) /\root_operand_placement head /\((forall ev,active_child head ev ->len_aligned head ev) /\beacon_packet_fields head) /\(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg)) /\
(message_warm_order head msg /\transaction_fields_after_record head tx) /\initial_mark_links head tx /\
let Live:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
((forall a b,reached driver head frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,b) ->
~rollback_priced_dispatch a ->Live a ->Live b) ->
(forall a ep fin,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached frame_finish_select a child_arm ep ->Live ep ->evaluate(child_arm,ep)=(None,fin) ->Live fin) ->
Live tailfin \/exists ep fin,mapped ep /\Live ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin)).
Proof.
intros D start Beacon Enter BSFrame Out Site U P Time Run Catalog Cell.
destruct(returning_system_catalog_preparation_outcome_tx_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Time Run Catalog Cell)as(after & tailfin & child & msg & before & last & packet & tx & log & buf & directory & floor & fence & first & target & stop & address & AF & TA
& MsgA & WarmA & JournalName & After & Tail & Before & Packet & Incorporate & End & Clock & TargetName & TargetLow & TargetNear & TargetAtChild & TargetRead & Builder & Fit & Span96 & PacketPublish & TxKeep & Prep).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof AF as(AFit & LF0 & _).
assert(B80:w2n bs+80<=w2n log).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
exact(system_bs_before_log input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site ltac:(lia) U P Catalog Builder JournalName). }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|];split;[exact JournalName|].
split;[exact After|split;[exact Tail|split;[exact Before|split;[exact Packet|split;[exact Incorporate|split;[exact End|split;[exact Clock|]]]]]]].
split;[exact TargetName|split;[exact Builder|split;[exact Fit|split;[exact Span96|split;[exact PacketPublish|split;[exact TxKeep|]]]]]].
assert(Cut:lower<=clock tailfin).
{ pose proof(reached_return_time _ _ _ _ After)as H;rewrite Run,Tail in H;cbn[snd]in H;lia. }
assert(Un:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
assert(Ready:
(exists s,reached process_child_tail after prepared s /\launch_rollback_seed s tx log address /\fresh_keep_h sys s tx /\
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child s child /\message_tables_owning s bs tx msg fence first owns /\
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after s child msg /\
(gas_cell s msg 168=Word(n2w 1) \/memory s target=memory after target)) ->
(exists launch launched head final ret,
reached process_child_tail after process_launch_tail launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\
quiet_system_message launch child /\active_child launch child /\message_tables_owning launch bs tx msg fence first owns /\
reached process_launch_tail launch driver head /\evaluate(driver,head)=(Some(panSem.Return ret),final) /\
state_frame tailfin=state_frame final /\launch_rollback_seed head tx log address /\
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head /\(driver_stack_placed head /\(forall ev,active_child head ev ->placed_frame_buffer head ev) /\root_operand_placement head /\((forall ev,active_child head ev ->len_aligned head ev) /\beacon_packet_fields head) /\(forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg)) /\
(message_warm_order head msg /\transaction_fields_after_record head tx) /\initial_mark_links head tx /\
let Live:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
((forall a b,reached driver head frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,b) ->
~rollback_priced_dispatch a ->Live a ->Live b) ->
(forall a ep fin,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached frame_finish_select a child_arm ep ->Live ep ->evaluate(child_arm,ep)=(None,fin) ->Live fin) ->
Live tailfin \/exists ep fin,mapped ep /\Live ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin))).
{ intros(s & At & Seed & TxS & Actual & Child & Group & Bound & (Link & Flag & Code) & Operand).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ After At)))as Root.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared s) Actual)
as(launch & launched & Path & Visit & _ & Call).
pose proof(evaluate_clock _ _ _ _ Actual)as STime.
pose proof(reached_return_time _ _ _ _ Visit)as LTime;rewrite Actual,Call in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(snapshot_launch_owned_catalog_pair input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D Un Pn Root ltac:(lia) Path Cover Group Bound)as(Names & LaunchTables & LaunchCatalog).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:active_child launch child)by(unfold active_child;now rewrite Names).
assert(SeedLow:launch_rollback_seed launch tx log address /\(forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)).
{ destruct(initialized_launch_record input ctxt s0 k lower launch child D Un Pn
(reached_trans _ _ _ _ _ _ Root Visit) LaunchTime Active)as(recL & FrL & CurL & FloorL & GapL).
assert(BoundRecL:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord recL))by(now rewrite Names in CurL).
assert(RoomL:w2n child+280<=dimword 64).
{ destruct(frame_record_room child FrL)as(HL & _).
change scratchEnd with 2965299200 in HL;change(dimword 64)with 18446744073709551616;lia. }
assert(CL:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ CL _ _ Root)as CsL.
assert(LowMem:forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)
by(intros a La;exact(prepared_launch_heap s launch recL CsL BoundRecL FloorL ltac:(lia) Path a ltac:(lia))).
split;[|exact LowMem]. exact(seed_low s launch tx log address Seed(fun k _=>f_equal(fun g=>FLOOKUP g k)Names)(reached_domain _ _ _ _ Visit)LowMem). }
destruct SeedLow as(SeedL & LowL).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as ToLaunch.
pose proof(evaluate_clock _ _ _ _ Run)as SysTime.
pose proof(first_beacon_operand_frame input ctxt s0 k sys lower target beacon D Beacon Enter BSFrame TargetName ltac:(lia) U P
process_launch_tail launch ToLaunch)as Miss.
assert(Quiet:quiet_system_message launch child).
{ destruct(initialized_launch_record input ctxt s0 k lower launch child D Un Pn
(reached_trans _ _ _ _ _ _ Root Visit) LaunchTime Active)as(rec & Fr & Cur & Floor & Gap).
assert(BoundRec:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Names in Cur).
assert(Room:w2n child+280<=dimword 64).
{ destruct(frame_record_room child Fr)as(H & _).
change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
pose proof Group as(hp & old & fresh & warm & _ & _ & High & BsEnd & TxEnd & Fence & MsgEnd & WarmEnd & _).
change(w2n hp<=scratchStart)in High.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C0 _ _ Root)as C.
apply(snapshot_system_recipient_quiet s launch child rec msg target C BoundRec Floor Gap Room
ltac:(lia) ltac:(lia) Path Link Flag).
destruct Code as[Disable|To];[now left|].
destruct Operand as[Disable|Preserved];[now left|].
right;split;[now rewrite To|intro Held;exact(Miss(eq_trans Held(eq_trans Preserved TargetRead)))]. }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Call)as(z & Back & Framed).
rewrite Actual in Back;injection Back as <-.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Actual,Call in T;cbn[snd]in T.
destruct(quiet_launch_source input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor owns msg fence first address (w2n packet+96)tailfin
D Un Pn ToLaunch LaunchTime Active Cover (conj LaunchTables LaunchCatalog)
Call Quiet SeedL ltac:(lia) B80 ltac:(lia) Framed)as(head & final & ret & PathH & RunH & Fr & ReadyH & Joint & LowH & Cases).
pose proof(launch_buffer_at_quiet_driver input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell s launch launch launched child head
D U P Out Site (reached_trans _ _ _ _ _ _ Out Site) Time Run
(prior_withdrawal_catalog_pair_base sys bo arr pl rows n bs cell Catalog) Cell
(reached_trans _ _ _ _ _ _ After At) ltac:(lia) Path eq_refl
(reached_trans _ _ _ _ _ _ After(reached_trans _ _ _ _ _ _ At Visit)) LaunchTime Active Quiet Call PathH)as(Slot & P1 & P2 & P3 & P4).
assert(SlotHead:forall ev,active_child head ev ->gas_cell head ev 112=panSem.Word msg)
by(intros ev E;rewrite Slot by exact E;exact Link).
pose proof(conj P1(conj P2(conj P3(conj P4 SlotHead))))as Placed.
pose proof(beacon_prepared_access input ctxt s0 k beacon sys fin lower rv after msg s D Beacon Enter BSFrame U P Time Run After MsgA At)as Access.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qak.declaration_domain guestAst _ s0 D)).
pose proof(head_order_from_prepared start sys fin after s head rv bs tx msg fence first owns M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ Out Site) Run (reached_trans _ _ _ _ _ _ After(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit PathH)))
(proj1 Joint) TxS (fun a K=>eq_trans(LowH a K)(LowL a K)) WarmA Access)as(Orders & Marks).
exists launch,launched,head,final,ret;exact(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Call(conj Quiet(conj Active(conj LaunchTables(conj PathH(conj RunH(conj Fr(conj ReadyH(conj Joint(conj Placed(conj Orders(conj Marks Cases))))))))))))). }
destruct Prep as[(_ & _ & _ & Normal)|(raised & dispatch & ended & val & finish & post & end_ & code_value &
RaisedReturn & ToDispatch & _ & _ & ToPost & Raised & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- exact(Ready Normal).
- destruct raised.
+ pose proof(evaluate_clock _ _ _ _ Run)as Ct.
destruct(beacon_preparation_normal input ctxt s0 k beacon sys lower D Beacon Enter BSFrame ltac:(lia) U P
fin rv after Run Time After)as(mid & Ok).
pose proof(eq_trans(eq_sym Ok)(RaisedReturn eq_refl))as Bad;discriminate Bad.
+ exact(Ready(proj2(proj2(Normal eq_refl)))).
Qed.
End Qb5C.

Module QcWX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q08 QbX Qb4 Qd1 QG Qc4 Qb0 Qa5 QcR Q5f Qnv Qm1 QDp Qcb Qou Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkm QakR QaaY QqI.
Import Qev Qbd Qd3 QeI Qae Qad.
Import QbB QA0 QAQ QAD QbZ Qbnw.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Import QbDq QclR Q5g Qw5 QcB QaY QbB Qay QaP QdE.
Import QXx QcF QaD QZ.
Lemma slab_keeps_initial_directory_count {F}(s t:state 64 F)lo buf (hp:word 64):
initialized_builder_tables s lo buf builder_rows ->w2n buf<=w2n hp ->slab_kept lo buf s t ->
gas_cell t lo 24=Word(n2w 0).
Proof.
intros Built Bound Keep.
destruct(initialized_empty_account_directory s lo buf hp Built Bound)
as(last & Name & Ix & Size & End & ks & ns & ord & half & Layout & _).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Pos) & _).
change(gas_cell s lo 24=Word(n2w 0))in Pos;unfold gas_cell in *.
rewrite Keep;[exact Pos| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QxV.
End QcWX.

Module QcC5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q08 QbX Qb4 Qd1 QG Qc4 Qb0 Qa5 QcR Q5f Qnv Qm1 QDp Qcb Qou Qbb Qah QQ Qak Qaf QJ QN QT Qab Qac Qaa QU Qav Qai Qap Qaz QaE QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkm QakR QaaY QqI.
Import Qev Qbd Qd3 QeI Qae Qad.
Import QbB QA0 QAQ QAD QbZ Qbnw.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Import QbDq QclR Q5g Qw5 QcB QaY Qay QaP QdE.
Import QaTH QaIJ QlV QagG.
Import Qam QaG.
Import QdI Qhz Qui.
Import QaA Q7k.
Import QbiD QaQ Qr2 QbE QaH Qby Qt2.
Import QcWX Qcw.
Import Qep.
Import QuV QoF QbsC QbG QbB Qaw Qbn Qas QpB QkC.
Import QeO QAE.

Import QaVv Qbiw Qfw Qdr Qfe QrB QZ Qap Qcc Qd0.
Theorem first_beacon_index_fields input ctxt s0 k b sys en lower bs pl rows n bo arr tx log buf cell floor fence head packet stop target:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence head)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->has_word b(strlit "pl")pl ->reached beacon_call_site b sys_body sys ->
state_frame sys=state_frame b ->lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->has_word sys(strlit "target")target ->reached sys_body sys system_incorporate_call en ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->system_builder_geometry sys bs tx arr buf floor ->
exists nib,let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
FLOOKUP(globals en)nibble_key=Some(ValWord nib) /\w2n pl+64<=w2n bs /\w2n(block_key_address bs)+52<=w2n bo /\w2n bo+72<=dimword 64 /\
forall a,system_early_catalog_cells pl bo a ->(104<=w2n a /\w2n a+8<=floor) /\index_scan_word owns lo bs arr buf a.
Proof.
intros owns D start Beacon Local At Frame Cut U P Target Here Prior Geometry.
pose proof(reached_trans _ _ _ _ _ _ Beacon At)as Root.
destruct(system_payload_witness_geometry input ctxt s0 k b sys system_incorporate_call en pl target lower D Beacon Local Root Target Cut U P Here)
as(nib & Name & N0 & N1 & TP).
destruct(initialized_beacon_target_payload input ctxt s0 k sys lower target D Root Cut U P Target)
as(b2 & hdr & bo2 & ar & pl2 & r2 & n2 & bs2 & Earlier & B2 & First & (BO & Hb & _) & _ & _ & (_ & BS & _) & Order & _).
assert(b2=b)by exact(unique_beacon_call_state start b2 b (evaluate_decls_functions _ guestAst s0 D) B2 Beacon);subst b2.
destruct Prior as((Bs & PlLow & PlEnd & _) & (idx & hp & key & journal & bl & tab & _ & _ & _ & _ & _ & _ & _ & Arr & (Bo & _) & _) & _).
assert(G:globals sys=globals b)by exact(f_equal (@globals 64 _) Frame).
rewrite <-G,Bs in BS;injection BS as <-. rewrite <-G,Bo in BO;injection BO as <-.
destruct Geometry as[Key [BL TL] Bound Buf Al End Floor].
assert(PL:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BE:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Scratch:w2n(block_key_address bs)+52<=w2n bo)by lia.
exists nib;cbn zeta;refine(conj Name(conj PlEnd(conj Scratch(conj BE _)))).
intros a Field;destruct(early_catalog_field_owned bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PL BE Field)as(p & len & R & W).
assert(Cover:exists p len,owns p len /\contained_word p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold index_scan_word;rewrite frame_slot_offset by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover.
Qed.
End QcC5.

Module QbYk.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Qa1J QIL Qv6 Qwe Qdh QaH Qb4 Qbd QbU Qbn Qaw Qar QiL QaE Qxp Qps Qcg QY Qaj.
Import ListNotations.
Open Scope N_scope.

Import string.
Import mlstring.
Import Parameters.
Import Qcyb QaGt QaJ Qbe QaS Qa3 QaD QaX QaG Qb2 Qa2 Qy5 QoW Qrt QtD Qae.

Import Q0N QaWq QaHo QqS Qco Qqy QbV Qad QbiB Qgo QZ QqE Qam.

 



Import Ast.
Import Qaya QaA QXe QcB Qceb QeO Qbtl QQ Qaf QG Qaa QJ QN QT.

 
End QbYk.

Module Qb5D.
Import Qbi4 Qim.
Import QbnP Ql2 Qq9 QZ Qh1.
Import QbgR QZh.
Import Qai0 Qd0 QU.
Import QBL QMw QkC.
Import QN.
Import Qaf.
Import QbEg QbEh QawZ QbsC QeO.
Import Qb0 QbX.
Import Qbtt.
Import QpS.
Import QXf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ QG Qaa Qac QT QJ QbG Qak.
Open Scope N_scope.
Local Abbreviation body := (function_body guestFn_get_code).
Import Qaw QY Qas Qbn QU QbB Qh8 QbZ Qfe QZ QJ.
Import alignment.
Import QrB Qep Qd0 Qap Qai QaY.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import panLang.
Import QrB Qbe.
Local Abbreviation scan_loop:=(While outer_guard account_scan_body).
Import QGi.
Import Qar Qam Qad.

Import Qtd QvG QpS QaQ.
 

Import Qup.
Import Qsg.
Import QoF Qak Qd0 Qav Qai.
Import Qth.
Import list.
Import pan_commonProps.
Import QbX Qap.
Import QbL Qar Qam Qad.
Import Qr2 Qaw.
Import QU Qaa QQ QT QJ QY.
Import QaQ Qa3 Qbe.
Import Qas.
Import Base.
Import words alignment.
Import QT QU QQ Qac QJ Qam Qad.


Import Qbn Qaw.
Import QG.
Import Qep Qh8 Qas.
Import QpS.
Import Qapy.


Import Qtd QaQ.
Import Qok.
Import Qth QrB.
Import Qsg QqS Qpm.
Import Qup QFL Qa3 Qbe QbL Qar QY.
Import Qavg Qre Qur QkC QyN QXf Qr2 Qgo.
Import QoW.
Import QZ.
Import QcC5 QaIU QKq Q7k QbB QoF QaY Qak.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

 
Import QaZh.
Theorem first_joined_incorporation input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:
let wanted:=system_early_catalog_cells pl bo in
let seed:=first_beacon_physical_regions en dir buf packet in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
let Reg:=fun u X=>indexed_account_scan_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\account_scan_workspace u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start output_init out ->reached output_init out sys_body sys ->
reached QG.entry_call start beacon_call_site beacon ->has_word beacon(strlit "pl")pl ->
reached beacon_call_site beacon sys_body sys ->state_frame sys=state_frame beacon ->
has_word sys(strlit "target")target ->prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->
reached sys_body sys system_incorporate_then_mark en ->has_word en(strlit "out")packet ->
evaluate(system_incorporate_call,en)=(None,t) ->evaluate(system_mark_dec,t)=(Some(panSem.Return rv),last) ->
state_frame returned=state_frame last ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
Tables en ->
storage_index_protected en bs tx buf arr ->rows_at_base en bs arr ->
reached sys_body sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
let P:=fun t=>floored_live t bs pl rows n bo arr tx livefloor log kbuf address (BuilderKeyBuffer buf) msg fence first (w2n packet+96) in
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin) ->
let bytes:=w2n stop-w2n packet in
96<=bytes ->w2n msg+176<=w2n packet ->
runtime_catalog_before en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
gas_cell en dir 24=Word(n2w 0) ->
message_warm_order tailfin msg ->
transaction_fields_after_record tailfin tx ->block_outer_empty tailfin bs ->
exists b final hp0 outer sources,
reached system_incorporate_call en builder_incorporation_call b /\
evaluate(builder_incorporation_call,b)=(None,final) /\state_frame b=state_frame en /\
storage_iterator_directory b tx hp0 outer sources /\
((exists h0 o,heap_ptr_at tailfin h0 /\storage_iterator_directory tailfin tx h0 o nil) ->sources=nil) /\
(((exists v,registered_storage_table sources v) ->
wanted (pl+n2w 48)%w /\
initial_scan_cache b bs pl tx msg fence first seed /\
forall mid,reached builder_incorporation_call b storage_outer_tail mid ->
let Loop:=fun X u=>indexed_storage_loop_state u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\account_scan_workspace u bs tx buf arr msg owns X /\storage_iterator_rows u hp0 sources X /\builder_storage_peer_facts u bs bo buf(storage_iterator_segments sources) /\storage_index_protected u bs tx buf arr) /\index_message_separation u msg) /\index_scan_observations b u tx wanted /\storage_outer_snapshot mid u tx in
(forall s X,reached storage_outer_tail mid(function_body guestFn_idx_start_storage)s ->Done s ->scan_headers s msg ->Loop X s ->account_scan_workspace s bs tx buf arr msg owns X ->scan_payload mid s bs pl msg X ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
(forall addr,has_word s(strlit "addr")addr ->indexed_transaction_address s tx addr) ->
scoped_storage_sites start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions s sources) /\
forall t v,evaluate(function_body guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->scan_payload mid t bs pl msg (read_mark_regions s t X))) ->
(forall y,sources<>nil ->reached system_incorporate_call en outer_stage y ->
inner_merge_entry_pairs y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->
joined_incorporation sys returned rv bs pl rows n bo arr cell).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal
Run Cut Tail Name Inc Mark Last U P Init Cb Rb
After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(prior_withdrawal_catalog_pair_base sys bo arr pl rows n bs cell Pair)as Prior.
destruct(system_incorporation_packet_floor input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet
D Out Site U P Cut Run Prior Cell Tail Name)as(Early & _).
destruct(publish_packet_keep input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)
as(a2 & f2 & c2 & b2 & p2 & A2 & T2 & B2 & O2 & D2 & E2 & K2 & G2).
destruct(publish_keep_transfer sys after tailfin en a2 f2 b2 child c2 packet p2
(path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ (reached_trans _ _ _ _ _ _ Out Site))
After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom & Byte & Keep & Keys).
 
assert(Rt:runtime_tables_owning tailfin bs tx msg fence first owns).
{ destruct Init as(X & _ & ((TablesE & _) & _) & _).
pose proof TablesE as(_ & _ & _ & _ & _ & _ & _ & BL0 & TL0 & MF0 & _).
refine(publish_runtime_tables en tailfin bs tx msg fence first owns packet bytes TablesE
(or_intror(conj eq_refl eq_refl)) Len ltac:(lia) ltac:(lia) Packet
ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia) _ _ _ (eq_sym Dom) (eq_sym Byte)
(fun a Outside=>eq_sym(Keep a Outside))).
all: symmetry;apply Keys;cbn;tauto. }
assert(Stable:index_message_separation en msg /\w2n dir<=w2n buf).
{ destruct Init as(X & _ & ((TablesE & Catalog) & Span & _) & _).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:message_warm_order en msg).
{ refine(message_warm_order_frame tailfin en msg ltac:(lia) _ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold contained_word in Within;rewrite frame_slot_offset in Within by lia;lia. }
exact(early_index_message_separation en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE (proj1 W)(proj2 W)).
- destruct Catalog as(h & parts & records & zones & old & fresh & index & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & ix & Nix & _ & Ready & _) & _).
pose proof(Span h ix H Nix Ready(table_address ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable & DirBuf).
assert(Here:reached sys_body sys system_incorporate_call en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(reached_return_time _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(first_beacon_index_fields input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target
D Beacon Local First Frame ltac:(lia) U P Target Here Prior Geo)as(nib & Ni & PL & BO & BOend & Fields).
assert(KB:FLOOKUP(globals en)builder_key=Some(ValWord buf)).
{ rewrite(system_builder_key_frame sys en _ (path_code _ _ (evaluate_decls_functions _ guestAst s0 D:code start=guest_table) _ _ (reached_trans _ _ _ _ _ _ Out Site)) Here).
exact(system_builder_key _ _ _ _ _ _ Geo). }
destruct Geo as[BufKey Ord Bound Buf Align Bend Floor].
pose proof(proj1 Ord)as O.
pose proof Prior as((BsG & _) & (idx & hp & key & j & bl & tab & _ & _ & _ & _ & _ & _ & _ & Arr & _ & BG & _ & Sp & _) & _).
rewrite BsG in BG;injection BG as <-.
assert(DirLow:floor<=w2n dir).
{ destruct Cat as(hc & pts & rs & zs & os0 & fs0 & ix & Hc & Dir & Blocks & Trans & GroupC & StrongC & Apart & N0 & Width0 & Low0 & Ready0 & Area & Scratch0 & Spec & Floors & _);exact(proj1 Floors). }
assert(Ms:sourceBase<=w2n msg).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & BL & TL & MF & _).
assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia. }
pose proof(proj1(proj2(Fields (pl+n2w 48)%w (or_introl eq_refl))))as Low.
rewrite frame_slot_offset in Low by(pose proof(w2n_lt bs);lia).
destruct(driver_incorporation_rows input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted
D (declaration_base _ _ _ D) Out (reached_trans _ _ _ _ _ _ Site Here) ltac:(lia) DirBuf Ord ltac:(lia) PL BO BOend
(fun a W=>proj1(Fields a W)) (fun a W=>or_intror W) Ms Init KB Ni ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(lia) Bend Align Stable (fun a W=>proj2(Fields a W)) U P ltac:(lia) Cb Rb Arr Buf Floor
(reached_trans _ _ _ _ _ _ Out Site) Here BufKey O ltac:(lia) Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)
as(b & final & hp0 & outer & sources & Build & BRun & Fr & Dir & Nil & End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites Inner;destruct(End Sites)as(Rows & Output & _ & _ & Post).
destruct(Post (fun _ W=>W) Inner)as(Catalog & Words).
exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _ (conj Journal(conj Early(conj Packet(conj _ (conj Rows(conj Output(conj Words Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia.
Qed.

Import QbYk Q0N QeO Qbtl Qco.
Import QaoR Qa9C Qar7 QayC QayN QaX.
 
End Qb5D.

Module Qab9.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbQL Qb0 QcB Qhp Qq4 Qa1 QaO QpB Qaw Qas Qbn Qco Qx2 QaY QfA Qcn QbG Qai QU QbB QeO QaR Qac Qaa QG QQ QN QT Qaf QJ QaA QcR Qc4.
Import QoF QaK.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_site:=(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Lemma returning_system_target_local {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists target,has_word s(strlit "target")target.
Proof.
intros C Run.
change(evaluate(Seq QcB.fresh_tx_call ext_site,s)=(Some(panSem.Return rv),t))in Run.
destruct(returning_sequence QcB.fresh_tx_call ext_site s t rv eq_refl Run)as(mid & Fresh & Rest).
assert(Cm:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Fresh);exact C).
destruct(returning_ext_target mid t rv Cm Rest)as(target & Target).
exists target;unfold has_word in *;now rewrite(discard_call_locals _ _ _ _ Fresh)in Target.
Qed.
End Qab9.

Module QPl.
Import Base.
Import words.
Import panSem.
Import QFL Qa2V QbE QaQ QY Qar Qbe QbL QbV Qbd QaJ QaS Qaz Qa2 Qam Qad QaD Qa3 Qgo QvG Qu7 Qa9A QXf QxV Qhz.
Open Scope N_scope.




Lemma ordered_transaction_read_pointer {F}(s:state 64 F)bs tx msg fence first owns (buf:word 64):
runtime_tables_owning s bs tx msg fence first owns ->transaction_fields_after_record s tx ->
w2n buf<=w2n tx ->w2n buf<=w2n(load_table(memory s)tx 40).
Proof.
intros(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _) Floor Before.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec Tr Member)as(xs & q & ys & E & (_ & Field) & _).
pose proof(Floor spec _ Member Field);change(gas_cell s tx 40=Word(table_address q))in Field.
change(w2n buf<=w2n(theWord(gas_cell s tx 40)));rewrite Field;cbn;lia.
Qed.

Theorem first_beacon_indexed_scan_state {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
let X:=first_beacon_physical_regions s dir buf packet in
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
initial_physical_storage_index s dir buf packet ->named_builder_indices_apart s ->
named_storage_index_apart s(load_table(memory s)bs 72) ->w2n buf<=w2n(load_table(memory s)tx 40) ->
indexed_account_scan_state s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros X R Phys Pair Block Bound;exact(conj R(conj(first_beacon_storage_index_span s dir buf packet Phys)(conj(conj Pair Block)(conj Bound(first_beacon_storage_index_coverage s dir buf packet Phys))))).
Qed.
End QPl.

Module Qbtu.
Import QkL.
Import Base Classical.
Import words.
Import panSem.
Import Qadt Q1b Q5g QdI Qhz Qui Qcw QaH Qbh QaJ QaQ Qbw QaS Qa2 Qbe QbL Qad QaG Qam Qeh QaX Qar QaD Qdt QY QU Qae Qt3 QkV Qv4.
Open Scope N_scope.

Import QXf QnZ QdK QiJ Qds QbV Qbd Qye Qdh.
Theorem first_beacon_covers_runtime_lookup {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
owns packet bytes ->96<=bytes ->88<=w2n bs ->w2n msg+176<=w2n packet ->
covers_runtime_lookup s bs tx msg owns(first_beacon_physical_regions s dir buf packet).
Proof.
intros (Runtime & h & parts & records & zones & os & fs & ix & H & Directory & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Packet & Heat) & IX) P Wide BL Order hp old fresh warm Hp BB TT WW Group a Where.
unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Cover:forall b len,catalog_protected_region parts records zones b len ->88<=w2n b ->24<=len ->w2n b+len<=w2n h ->segment_apart b len packet 96 ->first_beacon_physical_regions s dir buf packet b len).
{ intros b len (C & _) L W E A;right;refine(conj L(conj W(conj A _)));intros top At.
unfold heap_ptr_at in At;rewrite H in At;injection At as <-;split;[exact E|].
destruct Directory as(_ & _ & _ & _ & Ac & _);exists parts,(framed_builder_value s parts(fun _ ad=>records ad));auto. }
destruct Runtime as(heap & old0 & fresh0 & warm0 & Ptr & A & Max & BT & TF & FM & MF & Fst & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Where as[Cell|[Cell|[Cell|(r & b & len & I & S & Cell)]]].
- exists bs,80;split;[apply Cover;try exact(proj1 Regions);unfold segment_apart;lia|exact Cell].
- exists tx,72;split;[apply Cover;try exact(proj1(proj2 Regions));unfold segment_apart;lia|exact Cell].
- exists msg,176;split;[apply Cover;try exact(proj1 Heat);unfold segment_apart;lia|exact Cell].
- assert(R:forall r,List.In r((old++fresh)++warm) ->reusable_instance_ready s h r)by(intros item J;exact(proj1(proj1 Group item J))).
assert(Old:os=old)by(eapply(reusable_bound_rows_agree s h h bs _ _ _ B BB);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _ (or_introl J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
assert(Fresh:fs=fresh)by(eapply(reusable_bound_rows_agree s h h tx _ _ _ T TT);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _ (or_intror J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
subst os fs;assert(C:catalog_separates_table parts records zones r).
{ apply in_app_or in I as[Early|Warm];[exact(Sep r Early)|].
refine(catalog_bound_warm_rows s h parts records zones msg Heat warm WW _ r Warm).
intros item J;apply R;apply in_or_app;auto. }
destruct(R r I)as(Base & Wr & Stride & Live).
destruct(reusable_table_contents_segments s h _ _ _ _ Live Base Stride b len S)as(L & Size & End).
pose proof(proj2(proj1 Group r I)packet bytes b len P S)as Safe.
exists b,len;split;[apply Cover;[exact(C b len S)|exact L|exact Size|exact End|unfold segment_apart in *;lia]|exact Cell].
Qed.
End Qbtu.

Module Qbg1.
Import Base.
Import words.
Import panSem.
Import QFL Qa2V QbE QaQ QY Qar Qbe QbL QbV Qbd QaJ QaS Qaz Qa2 Qam Qad QaD Qa3 Qgo QvG Qu7 Qa9A QXf QxV Qhz.
Open Scope N_scope.

Import list.
Import QoF Qr2 QkC QdI QU8 Qap1 Qas QaH QaG QbE QZ.
Import Q5g QPl Qgo QpS Qu7 Qa9A QbiD Q1b QXf Qbtu Qa9C QxV QavQ QaoR Qtd.
Import QaC5.
 
Theorem paired_scan_entry {F}(sys en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head (owns:word 64->N->Prop):
let X:=first_beacon_physical_regions en dir buf packet in
beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence head floor owns en ->QxV.named_builder_indices_apart en ->
system_builder_geometry sys bs tx arr buf floor ->88<=w2n bs ->
owns packet bytes ->96<=bytes ->w2n msg+176<=w2n packet ->
transaction_fields_after_record en tx ->message_warm_order en msg ->
gas_cell en dir 24=Word(n2w 0) ->slab_joint (fun _ _=>False) buf dir buf en ->
indexed_account_scan_state en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X /\
account_scan_workspace en bs tx buf arr msg owns X.
Proof.
intros X (Group & Cat & (ProtEn & _)) Pairs Geometry Bs Packet Len Room Fields (Warm0 & Warm1) Zero Slab.
pose proof Group as(h & os & fs & ws & H & A & Max & BL & TL & MF & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Cat as(hc & parts & records & zones & old & fresh & index & _ & Dir & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Floors & _).
destruct Geometry as[Key0 [KeyLo KeyHi] ArrEnd BufLo Al BufHi Floor].
pose proof(proj1 Floors)as DirLow.
assert(StopBound:forall p,heap_ptr_at en p ->w2n packet+96<=w2n p).
{ intros p P0;unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-;pose proof(Bounds packet _ Packet);lia. }
pose proof(slab_storage_index_physical_regions en (fun _ _=>False) dir buf packet Slab (proj1(proj2 Dir)) ltac:(lia))as Phys.
pose proof(empty_directory_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Group Packet ltac:(lia) Cat Zero Warm0 Warm1)as Tables0.
pose proof(seed_first_beacon_physical_regions en (fun _ _=>False) buf dir packet bs pl rows n bo arr tx log cell floor msg fence head owns bytes Len Tables0 Slab ltac:(lia) ltac:(lia) StopBound)as Reg.
pose proof(registered_scan_storage_index_entry en (fun _ _=>False) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X Reg Slab Zero)as Registered.
destruct(first_beacon_regions_before_packet en dir buf packet (w2n arr+128)(block_key_address bs) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(intros hp Ptr;specialize(StopBound hp Ptr);lia))as(Prefix & Scratch & Buffer).
assert(Mk:protected_account_read_mark en bs tx X).
{ split;[now left|intros hp r Ptr Ready Slot;exact(first_beacon_transaction_row en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns hp r (Build_record_table 40 52 56 8) Tables0 Packet Len ltac:(cbn;tauto) Ptr Ready Slot)]. }
assert(Cov:account_index_tables_covered en bs X).
{ intros hp row Ptr Ready [Slot|Named].
- exact(first_beacon_record_row en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row account_index_table true Tables0 Packet ltac:(lia) ltac:(apply in_or_app;right;left;reflexivity) Ptr (fresh_instance_is_reusable en hp row Ready) Slot).
- exact(first_beacon_builder_index_row en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row Tables0 ltac:(lia) Ptr (fresh_instance_is_reusable en hp row Ready) Named). }
pose proof(ordered_transaction_read_pointer en bs tx msg fence head owns buf Group Fields ltac:(lia))as ReadBound.
assert(BlockApart:named_storage_index_apart en(load_table(memory en)bs 72)).
{ intros hp ix r Hp Nix Ri Rr Er.
pose proof(proj1 Registered)as(hq & osq & fsq & wsq & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blq & Tlq & _ & Grq & _).
assert(hq=hp)by(unfold heap_ptr_at in Hq,Hp;rewrite Hp in Hq;now injection Hq);subst hq.
assert(Rdq:forall q,List.In q(osq++fsq) ->reusable_instance_ready en hp q)by(intros q Iq;exact(proj1(proj1 Grq q(List.in_or_app _ _ _(or_introl Iq))))).
destruct(ProtEn hp osq fsq ix Hp Blq Tlq Rdq Nix Ri)as(_ & S2 & _).
destruct(row_binding_member en bs _ osq account_index_table Blq ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & ((_ & Gq) & _ & _)).
assert(Iq:List.In q(osq++fsq))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(r=q).
{ apply(reusable_address_unique en hp hp r q(fresh_instance_is_reusable en hp r Rr)(Rdq q Iq)).
rewrite Er;change(theWord(gas_cell en bs 72)=table_address q);change(gas_cell en bs 72=Word(table_address q))in Gq;rewrite Gq;reflexivity. }
subst r;intros b1 len c w Sr Si;exact(S2 b1 len c w(or_intror(or_intror(ex_intro _ q(conj Iq Sr))))Si). }
pose proof(first_beacon_indexed_scan_state en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns Registered Phys Pairs BlockApart ReadBound)as EnState.
split;[exact EnState|].
exact(conj Mk(conj(or_introl Buffer)(conj(or_introl Prefix)(conj Cov
(first_beacon_covers_runtime_lookup en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Tables0 Packet Len Bs Room))))).
Qed.
End Qbg1.

Module Qb5E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qc4 Qb0 QQ Qak QJ QN QT Qab Qaa Qav Qai QY.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qkm.
Import Qad.
Import QbB.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Import QbDq QclR Q5g Qw5 QcB QaY QbB QaP.
Import QcWX QPE Qcd6 Q0l Q1w Qbs.
 
Import QxV.
Theorem beacon_slab_frame input ctxt s0 k b first before fin rv lower lo buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start beacon_call_site b ->system_call_entry beacon_args b first ->
reached QG.entry_call start sys_body first ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
reached sys_body first system_incorporate_then_mark before ->
FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) ->
FLOOKUP(globals before)(strlit "bal_accounts")=Some(ValWord lo) ->
(slab_kept lo buf first before \/system_message_requirements start first lower lo buf) ->
gas_cell before lo 24=Word(n2w 0) /\slab_joint (fun _ _=>False) buf lo buf before /\named_builder_indices_apart before.
Proof.
intros D start At Entry Root U P Time Run Here Buf DirName Cond.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)as M.
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M Root)as Mf.
pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
destruct(QbDq.first_system_incorporation_slab input ctxt s0 k first lower D Root ltac:(lia) U P)
as(b2 & first2 & lo2 & buf2 & At2 & First & Same & Which & Builder & Buf2 & Low & (hp & Ptr & Size) & Route).
pose proof(unique_beacon_call_state start b2 b(proj1 M)At2 At)as ->.
destruct Which as[Eq|Later];[subst first2|exfalso;exact(canonical_not_after b first2 first (path_mapped _ _ _ _ M At) Entry First Later)].
rewrite Buf in Buf2;injection Buf2 as Ebuf;subst buf2.
destruct(system_reached_builder_globals first before _ (proj1 Mf)Here)as(Ix & Acc).
pose proof Builder as(last0 & Name & _).
change(FLOOKUP(globals first)(strlit "bal_accounts")=Some(ValWord lo2))in Name.
rewrite Acc,Name in DirName;injection DirName as Elo;subst lo2.
assert(Kept:slab_kept lo buf first before).
{ destruct Cond as[Ok|Msg];[exact Ok|].
destruct(Route fin rv Time Run Msg)as(other & last & Seen & _ & _ & _ & _ & Fr & _).
pose proof(incorporate_site_unique first other before(proj1 Mf)Seen Here)as ->;exact Fr. }
split;[exact(slab_keeps_initial_directory_count first before lo buf hp Builder ltac:(lia) Kept)|].
assert(Fresh:reached QG.entry_call start fresh_tx_call first)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_tx_site_heap start first fresh_tx_call M Base eq_refl Fresh)as(h & PH & _ & _ & Al).
unfold heap_ptr_at in Ptr;rewrite Ptr in PH;injection PH as <-.
assert(Cb:lower<=clock before).
{ pose proof(reached_return_time _ _ _ _ Here)as T;rewrite Run in T;cbn[snd]in T;destruct(evaluate(system_incorporate_then_mark,before))as[r z]eqn:E;cbn in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(incorporation_entry_arenas start before lower M Base U P(reached_trans _ _ _ _ _ _ Root Here)Cb)
as(stop & fp & sp & (Hstop & _) & _ & _ & _ & _ & _ & Align & _).
assert(Floor:allocated_through(w2n hp)(globals before)).
{ refine(incorporation_heap_frontier first before _ (proj1 Mf) _ Here);exists hp;split;[exact Ptr|lia]. }
destruct Floor as(g & Hg & Span);rewrite Hstop in Hg;injection Hg as <-.
split;[|exact(system_slab_keeps_builder_pair first before lo buf hp stop _ (proj1 Mf) Here Low ltac:(lia) Builder Kept (reached_domain _ _ _ _ Here) (reached_be _ _ _ _ Here) (proj1 Span))].
refine(slab_joint_frame (fun _ _=>False) buf lo buf first before
(slab_joint_at first lo buf hp (fun _ _=>False) Builder Low Ptr Al ltac:(lia)(proj2 Size)(fun _ _ Bad=>False_rect _ Bad))
(reached_domain _ _ _ _ Here) (reached_be _ _ _ _ Here) Acc Ix _ Kept).
intros h H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-;exists stop;exact(conj Hstop(conj Align Span)).
Qed.
End Qb5E.

Module QcC6.
Import Qa5y QaGx QaY1 Qap.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qaw QaeF Q5i Qa0u QbiE QaC5 Qby Qas QY Qbn Qre QZ QaE QuW Qdh QQ QqE QkC Qlp QN Qad Qgo.
Import Qaz Qfy Qam Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table.



Import QaSE QbnD QMt QaT Qd0 Qah Qw5 Qer Qac QG QJ Qab.
Local Example ancestor_storage_index:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Theorem beacon_ancestor_live {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:
let Inv:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F) in
let Live:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo in
mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
mapped start ->reached QG.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
Inv s ->driver_stack_placed s ->driver_orders bs pl bo msg tx head s ->Live s ->
(Inv t /\driver_orders bs pl bo msg tx head t) /\driver_stack_placed t /\Live t.
Proof.
intros Inv Live M PL Before After End BA Low M0 Site Fetch Call Pair (ev & rec & Fr & Lo & Gap & Stack) ((Warm & Fields) & Early) LiveS.
destruct LiveS as(prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _).
change(runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & _ & _ & _ & _ & Group & _).
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia) Call)
as(St & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch ancestor_counter Call)as J.
pose proof(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(frame_dispatch_call,s)(proj1 M)ancestor_storage_index _ _ Call)as Index.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B C;apply Mem;[exact B|lia]).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B C;apply W;[right;lia|exact C]).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).
pose proof(ancestor_lookup_layout s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm
Lay Pt A (conj(N.le_refl _)Max) ltac:(apply G;cbn;tauto) ltac:(apply G;cbn;tauto) Dom Byte W)as Post.
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(ancestor_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L hp old fresh warm
Before After G J Dom Byte W Lay Post (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- refine(beacon_post_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm
M Pair Lay Pt A (conj(N.le_refl _)Max) _ _ _ _ Dom Byte Low ltac:(lia) ltac:(lia) _ Post _).
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ intros [];[exact Index|apply G;cbn;tauto].
+ intros;apply Keep;lia.
+ exact(ancestor_group_words s t bs pl rows n bo arr tx log _ fence first hp _ Group W).
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply Keep;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
* unfold outside_ancestor;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_ & Below & _)];try rewrite frame_slot_offset by lia;lia.
* exact(driver_input_heap head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair) H a E).
Qed.
End QcC6.

Module QcC7.
Import Qa5y QaGx QaY1 Qap.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qaw QaeF Q5i Qa0u QbiE QaC5 Qby Qas QY Qbn Qre QZ QaE QuW Qdh QQ QqE QkC Qlp QN Qad Qgo.
Import Qaz Qfy Qam Qar.
Open Scope N_scope.
Local Opaque evaluate guest_table.



Theorem beacon_interval_live {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:
let Inv:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F) in
let Live:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo in
mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
(forall k,List.In k QaeF.rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp a,heap_ptr_at s hp ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl /\w2n sponge_frontier<=w2n a /\driver_workspace_order head a)) ->w2n a+8<=w2n hp ->sk_safe bs log a ->memory t a=memory s a) ->
Inv s ->driver_orders bs pl bo msg tx head s ->Live s ->
(Inv t /\driver_orders bs pl bo msg tx head t) /\Live t.
Proof.
intros Inv Live M PL Before After End BA Low G Index J Dom Byte W Pair ((Warm & Fields) & Early) LiveS.
destruct LiveS as(prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _).
change(runtime_lookup_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B C;apply(W hp a H);[left;lia|exact C|unfold sk_safe;lia]).
split.
2:{ destruct(beacon_interval_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo L
Before After G J Dom Byte ltac:(intros top x Ptr Lx Ux Safe;exact(W top x Ptr ltac:(left;lia) Ux Safe)) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next & (count & Post) & Floor).
exists next;split;[exists count,L;exact Post|exact Floor]. }
split.
- refine(beacon_key_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm
M Pair Lay _ A (conj(N.le_refl _)Max) _ _ _ _ Dom Byte Low ltac:(lia) ltac:(lia) _ _).
+ unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H.
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ intros [];[exact Index|apply G;cbn;tauto].
+ intros;apply Keep;lia.
+ intros a Cell;apply(W hp a H).
* left;pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell);lia.
* exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell).
* intros K1 K2.
destruct Cell as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold contained_word in C;try lia.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Key:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first (block_key_address bs) 64)
by(left;apply Qfy.active_key_region).
specialize(Away _ _ b len Key Seg);unfold segment_apart in Away;lia.
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply Keep;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply(W hp a H).
* destruct E as[Old|(LowWord & _ & FrontierWord & WorkspaceWord & _)].
-- left;destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
-- right;auto.
* exact(driver_input_heap head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair) H a E).
* intros K1 K2;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_ & Below & _)];try rewrite frame_slot_offset by lia;lia.
Qed.
End QcC7.

Module QcC8.
Import Qa5y QaGx QaY1 Qap.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import Qaw BBCopy QaeF QEO QbDR Q5i Qbbw QarV QaHu QbXs Qaxq Qbny Qs3 QaC5 Qtw Qas QY QT Qah Qbn Qre QdR QaT QZ QaK QaE Qdh QQ QqE QaR QkC QbO Qab Qai Qer QJ Qaa QN Qam Qw5 QG QxV Qgo.
Import Qaxr QaL7.
Open Scope N_scope.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.

Import ListNotations.




Theorem local_beacon_log_live start sys head s t lower op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:
let main:=function_body guestFn_process_unchecked_system_transaction in
let Inv:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory) in
let Live:=fun x:state 64 HostMemory.HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Inv s ->driver_stack_placed s ->driver_orders bs pl bo msg tx head s ->Live s ->
beacon_log_ready s bs pl rows n bo arr tx log buf address msg fence first lo ->
(Inv t /\driver_orders bs pl bo msg tx head t) /\driver_stack_placed t /\Live t.
Proof.
intros main Inv Live M Base U P Root Path At Time AtHead Range Fetch Call After PL BO Pair
(child & r & Fr & Lo & Gap & E' & R' & _) ((Warm & Fields) & Early) LiveS Ready.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(beacon_log_storage s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After LiveS Ready)
as(L & hp & old & fresh & warm & Rows & Lay & Storage).
destruct(copy_cells s ev Buf Arena (Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
pose proof(dispatch_counter_frame s t _ Ms Fetch (log_counters op Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(item & b & len & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists item,b,len;split;[apply in_or_app;now right|auto]. }
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(log_rows_post s t ev rec bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte J (conj St(conj Bs(conj Ts(conj (fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot)))))))))
as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- destruct memory_route_keys as(KT & KF & KA).
refine(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Ms Pair Lay Pt Al Span Bs Ts _ _ Dom Byte (fun a K=>Keep a(or_intror K)) LK).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(frame_dispatch_call,s)(proj1 Ms)KA _ _ Call).
+ intros [].
* exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(frame_dispatch_call,s)(proj1 Ms)KT _ _ Call).
* exact(run_keeps_key _ _ (proj1 system_account_index_name)(frame_dispatch_call,s)(proj1 Ms)KF _ _ Call).
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply LK;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Keep;right.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|(_ & Below & _)];try rewrite frame_slot_offset by lia;lia.
Qed.

Import QbwA.
End QcC8.

Module Qdtd.
Import Qcc QcJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH QdZ Qpu Q0k QaAK QbIz QVW Qp5 QmL QcBE QaA6 Qas Qel QT QU Qm6 Qpy Qav Qap QZ Qcj Qak Qmg QaE Qi5 Qa4 QbC QqL QgM QQ QcP Qa6 QcQ Qea Qab Qai Qcbv Qct QJ QhL Qac Qaa QN QpO QG Qxl QdJ Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.



Theorem account_tail_catalog input ctxt s0 k fb T chg (ext:bool) sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
let Rows:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(ext=true ->forall en z v aa ak,
reached main sys (account_lookup_body ext) en ->guest_arenas en ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->evaluate(account_lookup_body ext,en)=(Some(panSem.Return v),z) ->
Rows en ->startup_stack z ev rec /\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main builder Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After SP Nib OriginHead PL O BA DirLow Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Frame:forall x y,state_frame y=state_frame x ->Rows x ->Rows y)
by exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(Operand:forall x y,mapped x ->operand_heap x y ->Rows x ->Rows y).
{ intros x y Mx (G & Dom & Byte & Words).
apply(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte);[intros;now rewrite G|now rewrite G|exact Words]. }
assert(Stack:forall stmt x y fuel o,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->startup_stack x ev rec ->evaluate(stmt,x)=(o,y) ->launch_flow o ->Rows x ->Rows y).
{ intros stmt x y fuel o Check Mx St Call Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte (fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(stack_phrase_keeps_storage_index stmt x y fuel o Check Mx Call Flow) Words). }
destruct(bal_pop_step_reads _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(Operand h t Ms Done Init)|apply(Frame l1 t F1)].
pose proof(Operand h u1 Ms Keep1 Init)as Rows1.
destruct(bal_mask_buffer_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(Frame l2 l1 F2).
pose proof(Operand u1 u2 M1 Keep2 Rows1)as Rows2.
destruct(bal_access_step_reads _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(Operand u2 l2 M2 Done Rows2)|apply(Frame l3 l2 F3)].
pose proof(Operand u2 u3 M2 Keep3 Rows2)as Rows3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3 (proj1 LF3) E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3 (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start bal_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "c") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof(bal_warm_catalog u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c (strlit "c") head buf cell dir floor packet stop M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before DirLow ltac:(lia) ltac:(lia) Rows4)as Rows5.
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Frame last l3 Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys (account_lookup_body ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Frame u5 en eq_refl Rows5).
assert(HZ:startup_stack z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:lookup_key en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(beacon_get_account input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ v
D M0 Sys Site U P RowsE PL Before ltac:(lia) O BA DirLow SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(Stack T u6 last 3%nat r Ct (path_mapped _ _ _ _ Ms Next)
(startup_stack_data z u6 ev rec eq_refl (proj1 HZ)) Tail Lf
(Frame z u6 eq_refl (proj2 HZ))).
Qed.
End Qdtd.

Module QcWY.
Import Qcc QcJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkH Qy0 Qpu QaFy Qa1L QbIz Qp5 QmL Qas QT QU QaY3 QaEo Qap QZ Qak QaE Qi5 Qsl QQ QcP Qa6 QcQ Qab Qai Qct QJ QaY QhL Qg2 Qac Qaa QaH QN QG Qaz Qao QdJ Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Theorem ext_code_catalog input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
reached QG.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
G ef.
Proof.
intros D start builder G Sys Visit U P Time Sponge Gap After SP Nib OriginHead PL O BA Low Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(VisitEn:reached(function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account)en).
{ exact(Qaa.reached_trans _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(beacon_get_account input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1
D M0 Sys VisitEn U P (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)
PL Before ltac:(lia) O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(exists [(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(beacon_code_getter head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2 (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)
C2 PL (proj1 Order) Gap ltac:(lia) O BA Low Me2 Sk Body2)as Cache2.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
Theorem size_read_catalog input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(function_body guestFn_ext_code_of)en ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
guest_arenas en ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
has_word en(strlit "addr")(ev+n2w 240)%w ->
evaluate(function_body guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G en ->
startup_stack z ev rec /\G z.
Proof.
intros D start builder G main Sys Site U P Time Sponge Order Arena B Key Run Gap After SP Nib OriginHead PL O BA Low Rows.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

split.
- destruct(code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & _) & _);exact Stack.
- pose proof(reached_return_time _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(ext_code_catalog input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first (ev+n2w 240)%w
D Sys Site U P (N.le_trans _ _ _ Time Ck) Sponge Gap After SP Nib OriginHead PL O BA Low Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End QcWY.

Module QcC9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu Qp5 Qby Qel Qah Qig QIF Qaq Qcq QEs QaE QbC QQ QcQ Qea QqO Qcbv Qct QJ Qlp QN QG Qxl Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Example expand_catalog_frame:List.Forall expand_keeps_global (builder_index_name true::catalog_opcode_keys).
Proof. repeat (apply Forall_cons;[unfold expand_keeps_global;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma copy_expand_catalog {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head buf cell dir floor packet stop:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached QG.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
QJ.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(Keep:forall key,List.In key(builder_index_name true::catalog_opcode_keys) ->
FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed & Ok).
exact(run_keeps_key key expand_member Closed (expand_body,u) (proj1 M) Ok _ t Body). }
intros _ _.
exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be
(fun key I=>Keep key(or_intror I))(Keep _ (or_introl eq_refl)) Low).
Qed.

Lemma stack_catalog {F}(head:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop stmt x y ev rec fuel o:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->frame_record ev ->startup_stack x ev rec ->evaluate(stmt,x)=(o,y) ->launch_flow o ->G x ->G y.
Proof.
intros G Check Mx Fr St Call Flow.
destruct(stack_phrase_catalog_footprint stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte (fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(stack_phrase_keeps_storage_index stmt x y fuel o Check Mx Call Flow) Words).
Qed.
End QcC9.

Module Qdte.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QaAK QaFy QcC9 QZ7 QbgB QJb QN3 Qp5 QmL QcBE QaA6 Qnc Qas Qel QY QU Qav Qkp Qcj Qcq Qak Qmg QaE Qa4 QbC QqL QgM QQ QcP QcQ Qea Qab Qai QJ Qac Qag Qbx Qaa QN QG Qay.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem copy_charge_catalog input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n log<=floor ->w2n log<=w2n arr+128 ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start builder Root Buf Bh U P Before After DirLo ArrLo Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h t Ms H Rows)|intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K)]. }
pose proof(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h u3 Ms H3 Rows)as Rows3.
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop l3 t F3 (stack_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop copy_charge u3 l3 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Lf Rows3)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(stack_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop copy_charge u3 u4 ev rec 2 _ Cc M3 Fr (proj1 LF3) E Logic.I Rows3)as Rows4.
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
pose proof(bal_warm_catalog u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c (strlit "acc") head buf cell dir floor packet stop
M4 (conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 Before DirLo ArrLo ltac:(lia) Rows4)as Rows5.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.
End Qdte.

Module Qdtf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QdZ Qpu QaAK QaFy QcC9 QZ7 Q1G QbgF QVW Qp5 QpA Qamw Qel QT Qxe Qa8c Qcq QaE Qa4 QbC QtC QQ QcQ Qea Qab Qct Qan QJ Qbt Qag QN QpO QgD Qao.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Lemma copy_buffer_heap {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\operand_heap x z.
Proof.
intros Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(conj G(conj D(conj B Low))). }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.


Local Lemma heap_chain {F}(x y z:state 64 F):
operand_heap x y ->operand_heap y z ->operand_heap x z.
Proof.
intros (G & D & B & W) (G' & D' & B' & W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun a U=>eq_trans(W' a U)(W a U))))).
Qed.

Lemma copy_tail_catalog {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head buf cell dir floor packet stop:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before After Rows M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\operand_heap x u).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G).
split;[exact(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(buffer_data_transfer s t ev E Fp)|].
apply(heap_chain x s t G);exact(conj(f_equal snd E)(conj D(conj H (fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_heap u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy(heap_chain x u y K Cells))). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
assert(Id:operand_heap x x)by(repeat split;reflexivity).
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Id))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z M K Rows)).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf Id))E Logic.I)as(I & _ & K).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:checked_effects(effect_function stack_effect 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(stack_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop copy_pc y z ev rec 3 r CheckPC My Fr St R Lf (catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M K Rows)).
Qed.
End Qdtf.

Module Qdtg.
Import Qcc QcJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qpu Qdte QcC9 QZ7 Qa8b Qa5F QaXI QaY6 Q1G QbgF QcWY Qa1L QJb QN3 Qp5 QmL Qdtf Qas QT QU Qpy Qig Qap Qkp QZ Qcq Qak QEs QaE Qa4 QQ Qa6 QcQ Qab Qai Qct Qan QJ QaY Qac Qag Qbx Qaa QN QbiI QG QgD Qaz Qao QdJ Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Theorem copy_lookup_catalog input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
let fb:=function_body guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->storage_key_order bs tx ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h copy_after_code u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u /\(len_aligned h ev ->metered_stack h u ev rec) /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start builder main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(copy_charge_catalog input ctxt s0 k copy_after_warm h t r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D Root Buf Bh U P Before After DirLow ltac:(lia) Rows Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & RowsX & Gx & Addr & Rx & F)].
{ left;exact Done. }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(copy_expand_catalog start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head buf cell dir floor packet stop
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
destruct(copy_expand_reads start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(bal_inv_frame h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(bal_inv_frame h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(reached_return_time _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(ext_code_catalog input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first (ev+n2w 240)%w
D Sys CodeSite U P (N.le_trans _ _ _ Time Ct) Sponge KeyGap After SP Nib OriginHead PL O BA DirLow
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y en Frame RowsY) RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(buffered_code_read_post input ctxt s0 k sys en z (ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys (reached_trans _ _ _ _ _ _ At In) U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en en z (ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys (reached_trans _ _ _ _ _ _ At In) (reached_root _ _) U P Time Sponge Ix Order Kaddr (or_introl(conj Hi Fit)) Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:len_aligned h ev ->metered_stack h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached QG.entry_call start expand_body dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(initialized_expansion_request start dx C Inside)as(amount & Arg & Small).
pose proof(metered_expansion start h ev rec Ms Fr Gap dx y amount rv Inside M (Gx Al)
(proj1(proj1(proj1(proj2 Bx)))) Bf Ba Arg Small Eval)as Gy.
pose proof(metered_data h y u5 ev rec (f_equal (@memory_globals _)Frame)Gy)as G5.
refine(metered_fields h u5 u ev rec G5 (proj1(proj1(proj1(proj2 Bz)))) _).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(bal_inv_frame h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
Theorem extcopy_body_catalog input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=function_body guestFn_process_unchecked_system_transaction in
copy_ready h ->placed_frame_buffer h ev ->
reached QG.entry_call start main sys ->reached main sys (function_body guestFn_op_extcodecopy)h ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->
evaluate(function_body guestFn_op_extcodecopy,h)=(r,y) ->finish_or_error r ->
startup_stack y ev rec /\beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y.
Proof.
intros D start builder main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(copy_lookup_catalog input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D Sys Site Time Order Bh Live Floor U V Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
placed_frame_buffer v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(copy_ready_span h ev rec Ms Fr Gap (proj1(proj1 J)) Bh Ready h eq_refl
(seen_journal_cells h ev (proj1 Ms) Warm Code) u Su site args v Here AtCall Bv). }
destruct(copy_tail_catalog u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head buf cell dir floor packet stop Before After Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(startup_stack_data last y ev rec(f_equal (@memory_globals _)Frame)St)(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last y Frame Cl)).
Qed.
End Qdtg.

Module Qco3.
Import QjK.
Import Qcc QcJ.
Import Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qpu QcmU Qdtd QaAK QEO QcWY Qbbw Qs3 Qp5 QmL QaAh QaO5 QcmT QFl Qas QT Qm6 QWp Qap Qre QpJ QaT QaK Qtm QaE Qp9 QQ QaR Qab Qai Qer Qct QJ QaY Qaa QN QG Qaz QdJ.
Import Qdtg Qccd BBCopy Qag QgD Qcq.
Import Qaxr QaL7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Theorem local_beacon_balance_dispatch input ctxt s0 k op lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start lower ->saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->(op=49 \/op=63 \/op=59 \/op=60) ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->Live s ->G t /\driver_stack_placed t /\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Kind Fetch Call Before (prior & (rn & items & State) & Floor).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(_ & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
assert(Keep:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y [Eq|(Mx & Dm & Byte & Keys & Idx)] Words Gx.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:floored_rows t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\G t /\startup_stack t ev rec).
2:{ destruct Result as((next & (count & End) & Bound) & Gt & StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(placed_rows_dispatch G Keep main sys s t ev rec op bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(destruct Kind as[->|[->|[->| ->]]];cbn;auto 8) Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y out Visit Eq Run Good.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq
(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(rj_frame s h h root stack ev rec tail l bs tx msg fence first N Eq
(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj (conj X(conj C(fun _ _=>eq_refl)))(conj(conj St L)Ix))))as(_ & _ & LF & Ih).
assert(Bh:bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj J(conj LF Ih))).
assert(Ty:lower<=clock y).
{ pose proof(reached_return_time _ _ _ _ Visit)as Ht;rewrite Run in Ht;exact(N.le_trans _ _ _ Time Ht). }
assert(BaseS:w2n sponge_frontier<=w2n bs)by lia.
destruct Kind as[->|[->|[->| ->]]].
- destruct(account_tail_reads input ctxt s0 k _ bal_tail bal_charge false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa & ak & _ & _ & Ly & _).
split.
+ exact(account_tail_rows input ctxt s0 k _ bal_tail bal_charge false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first (n2w 0) address lo items
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate) Rh).
+ split;[|exact(proj1 Ly)].
exact(account_tail_catalog input ctxt s0 k _ bal_tail bal_charge false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D op_balance_shape(proj1 account_tails_checked) account_charge_checked Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate) Gh).
- destruct(account_tail_reads input ctxt s0 k _ hash_tail bal_charge false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa & ak & _ & _ & Ly & _).
split.
+ exact(account_tail_rows input ctxt s0 k _ hash_tail bal_charge false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first (n2w 0) address lo items
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate) Rh).
+ split;[|exact(proj1 Ly)].
exact(account_tail_catalog input ctxt s0 k _ hash_tail bal_charge false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D op_extcodehash_shape(proj2 account_tails_checked) account_charge_checked Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate) Gh).
- destruct(account_tail_reads input ctxt s0 k _ size_tail size_charge true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa & ak & _ & _ & Ly & _).
split.
+ refine(account_tail_rows input ctxt s0 k _ size_tail size_charge true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first (n2w 0) address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Visit Time Order Bh BaseS U P Run Good Ty B After _ Rh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Rows.
exact(size_read_rows input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' first (n2w 0) address lo items
D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Rows).
+ split;[|exact(proj1 Ly)].
refine(account_tail_catalog input ctxt s0 k _ size_tail size_charge true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks) Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low _ Gh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Cat.
exact(size_read_catalog input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first aa' ak' head buf cell dir floor packet stop
D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Sponge Nib OriginHead PL O BA Low Cat).
- change(reached main sys (function_body guestFn_op_extcodecopy)h)in Visit.
change(evaluate(function_body guestFn_op_extcodecopy,h)=(out,y))in Run.
pose proof(buffer_data_transfer s h ev(f_equal (@memory_globals _)Eq)Buf)as Buffer.
assert(Copy:copy_ready h).
{ intros active Aev;change(copy_range_check(memory(state_frame h))active=true);rewrite Eq.
apply Ready;change(active_child(state_frame s)active);rewrite <-Eq;exact Aev. }
destruct(extcopy_body_rows input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first (n2w 0) address lo items
D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Rh Run Good)as(Stack & Rows).
split;[exact Rows|split;[|exact Stack]].
exact(proj2(extcopy_body_catalog input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Sponge Nib OriginHead PL O BA Low Gh Run Good)).
Qed.

Import QbwA.
End Qco3.

Module Qdth.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QcUv QbII Qanc QatO QG QJ Qc9 Qai QaO QcR Qc4 QbN Qaw Qaz QxF QiQ Qk0 Qbm QaR Qa6 Qdo Qdd Qet QY QU QaP QQ QN QT Qad Qb0 QeO Qap Qaa Qac Qapx Qbd QvZ QqI QcJ Qcc.

Import QaDM.
Open Scope N_scope.

Theorem initialized_first_system_opened_forest input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists beacon first ws bs lo hi,
reached QG.entry_call start beacon_call_site beacon /\
reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame beacon /\
(first=sys \/after_system_return beacon_args beacon after_beacon first sys) /\
initialized_witness_bounds lo hi /\witness_cache_after_workspaces start ws /\
forall selected,reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)selected ->
state_frame selected=state_frame beacon ->
forall fin ret,lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists en after last frame msg te tx log builder pl rows n bo arr item fence head,
reached (function_body guestFn_process_unchecked_system_transaction)selected process_body en /\
reached process_body en process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\
active_message_tables after bs pl rows n bo arr tx log builder msg fence head /\
system_recipient_inputs after msg bs /\message_warm_handle after frame msg /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
witness_storage_cache after bs ws item /\block_witness_forest after ws bs lo hi /\
registered_witness_layout start after ws lo hi.
Proof.
intros D start Site Cut Prior Saved.
destruct(initialized_first_system_witness_layout input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon & first & bs & pl & rows & n & bo & arr & ws & item & Beacon & First & Frame & Choice &
Base & Bs & Tables & KeyOrder & Workspace & Cache & Older & lo & hi & SourceLow & Forest & Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:state_frame selected=state_frame first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))
by(rewrite(f_equal (@globals _ _) SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:prepared_block_tables selected bs pl rows n bo arr)
by(change(prepared_block_tables(state_frame selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(witness_cache_state_frame first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(witness_forest_state_frame first selected ws bs lo hi SelectedFrame (proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(returning_system_open_witness_cache input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item
D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)
as(en & after & last & frame & msg & te & tx & log & builder & Entry & At & Ret & (Child & Message) &
Open & Packet & Link & Empty & Group & Cached & (Order & Floor) & (fence & head & Active & Inputs & Warm) & Preserve & OlderOpen).
destruct Group as(hp & old & new & Ptr & _ & Limit & BsBefore & TxBefore & BsKeep & _).
assert(Alloc:allocated_through(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:block_witness_forest after ws bs lo hi)
by(exact(conj BsKeep(conj Alloc (conj (Preserve lo hi SelectedForest)
(proj2(proj2(proj2 Forest))))))).
assert(RegistryAfter:registered_witness_layout start after ws lo hi).
{ apply(witness_older_frame_preserves_layout start first after bs ws lo hi).
- exact(witness_older_frame_trans start first selected after bs
(witness_older_frame_state start first selected bs SelectedFrame) OlderOpen).
- exact Registry.
- exact(witness_cache_record_before_heap first bs ws item Cache).
- exact(proj2(proj2(proj2 Forest))).
- destruct(proj2(proj2(proj2 Workspace)))as(nib & Binding & _);now exists nib. }
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End Qdth.

Module Qdti.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdth QcUx QcBi Qanc QatO QaP Qae QG QJ QaY Qaa Qai QaO QcR Qc4 Qb0 Qc9 QaR QeO QAE QaL Qcn Qdo Qac QT QN Qaf Qou Qbb Qbr Qah QvZ QqI QcJ Qcc.

Import QaDM.
Open Scope N_scope.
Local Opaque evaluate.

Local Example child_tail_keeps_bs:
keeps_key(strlit "bs")after_init_name process_child_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem initialized_first_system_launch_forest input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
exists beacon first ws bs lo hi,
reached QG.entry_call start beacon_call_site beacon /\
reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)first /\state_frame first=state_frame beacon /\
(first=sys \/after_system_return beacon_args beacon after_beacon first sys) /\
initialized_witness_bounds lo hi /\witness_cache_after_workspaces start ws /\
forall selected,reached beacon_call_site beacon (function_body guestFn_process_unchecked_system_transaction)selected ->
state_frame selected=state_frame beacon ->
forall fin ret,lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists after last child,
reached (function_body guestFn_process_unchecked_system_transaction)selected process_child_tail after /\
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),last) /\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\
exists finish,journal_child_exit true after finish last(ValWord child)) \/
exists launch launched item,reached process_child_tail after process_launch_tail launch /\
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched) /\
hi<=w2n ws /\w2n bs<=scratchStart /\lower<=clock launch /\
FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\
witness_storage_cache launch bs ws item /\protected_witness_forest launch ws bs lo hi /\
registered_witness_layout start launch ws lo hi).
Proof.
intros D start Site Cut Prior Saved.
destruct(initialized_first_system_opened_forest input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon & first & ws & bs & lo & hi & Beacon & First & Frame & Choice & SourceLow & Workspaces & Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)
as(en & after & last & child & msg & te & tx & log & builder & pl & rows & n & bo & arr & item & fence & head &
Entry & At & Ret & Child & Msg & Layout & Packet & Link & Empty & Group & Inputs & Warm & Order & Floor & Cache & Forest & Registry).
pose proof(reached_trans _ _ _ _ _ _ Entry At)as Tail.
pose proof(reached_return_time _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(returning_preparation_witness_cache input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item
D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)
as[Fail|(post & Prepared & Finishes & Cached & Protect & OlderPrep)].
- now left.
- right.
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)
as(launch & launched & Path & Launch & _ & RunLaunch).
assert(ReachPost:reached QG.entry_call start prepared post)
by(exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp & Heap & Fit & Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(snapshot_launch_keeps_witness_cache input ctxt s0 k lower post launch bs ws item
D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache & Keeps & OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(reached_return_time _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _
(path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Reach Tail)) child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
apply(witness_older_frame_preserves_layout start after launch bs ws lo hi).
+ exact(witness_older_frame_trans start after post launch bs OlderPrep OlderLaunch).
+ exact Registry.
+ exact(witness_cache_record_before_heap after bs ws item Cache).
+ exact(proj2(proj2(proj2 Forest))).
+ destruct(proj2(proj2(proj2 Workspaces)))as(nib & Binding & _);now exists nib.
Qed.
End Qdti.

Module Qdtj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdti QbAt Qkm QPk QSY Q9M QaK Qaw Qbn Qco QXO Qanc Qdo Qc9 QaP Qad QcR Qc4 Qb0 QeO Qcn QfA QG Qaf QJ Qaa Qac QN QT Qai QaO QaY QaR QvZ QqI QcJ Qcc.

Import QaDM.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent guest_table.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem first_beacon_quiet_driver_witness input ctxt s0 k lower b first fin rv
after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from QG.entry_call start lower ->
saved_pair_words QG.entry_call start lower ->
reached QG.entry_call start beacon_call_site b ->
reached beacon_call_site b body first ->state_frame first=state_frame b ->
lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->
reached body first process_child_tail after ->reached process_child_tail after prepared post ->
reached process_child_tail after process_launch_tail launch ->
evaluate(process_launch_tail,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->
reached process_launch_tail launch driver head ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->
active_child launch child ->quiet_system_message launch child ->
message_tables_owning launch bs tx msg fence tab
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence tab)packet stop) ->
exists ws lo hi item,
initialized_witness_bounds lo hi /\witness_cache_after_workspaces start ws /\
lower<=clock head /\w2n bs<=scratchStart /\
witness_storage_cache head bs ws item /\block_witness_forest head ws bs lo hi /\
registered_witness_layout start head ws lo hi.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=guest_table).
{ change(code s0=guest_table);unfold guest_table;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(path_code _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(initialized_first_system_launch_forest input ctxt s0 k first lower D Sys Early Prior Saved)
as(beacon & entry & ws & block & lo & hi & Visit & Site & InitFrame & Choice & Base & Workspace & FromEntry).
pose proof(unique_beacon_call_state start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other & tailfin & frame & Other & Tail & Cases).
assert(other=after).
{ apply(unique_system_preparation first other after Cfirst).
- exact(reached_trans _ _ _ _ _ _ Other(child_tail_preparation_site other)).
- exact(reached_trans _ _ _ _ _ _ At(child_tail_preparation_site after)). }
subst other.
destruct Cases as[(Raised & finish & Exit)|(original & launched & item & Orig & Returns & End & Limit & Before & Bs & Cache & Forest & Registry)].
{ destruct(reached_prepared_normal after post (path_code _ _ Cfirst _ _ At)Prepared)as(mid & Normal).
congruence. }
pose proof(reached_trans _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(reached_trans _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(unique_system_launch first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp & old & fresh & warm & Ptr & Align & Fit & BsBefore & TxBefore & Fence & Msg & Arr & Slot & _).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:active_message_tables launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(narrow_message_tables launch bs tx msg fence tab _
(message_table_regions bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W) Own). }
assert(PriorPlus:unpaired_releases_from QG.entry_call start(lower+1))
by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:saved_pair_words QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(matched_quiet_driver_witness_forest input ctxt s0 k first launch launch launched_child
lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt
Before RunLaunch Cache Forest Child Active Quiet Limit)
as(driver_entry & final & value & DriverAt & Exec & Same & Tables & Cached & Protected & Older).
assert(driver_entry=head).
{ apply(unique_system_driver first driver_entry head Cfirst).
- exact(reached_trans _ _ _ _ _ _ LaunchAt DriverAt).
- exact(reached_trans _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h & ls & fs & ws' & Heap & _ & Max & Block & Tx & Gap & Message & Table & Key & _).
assert(Alloc:allocated_through(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
assert(RegistryAtHead:registered_witness_layout start head ws lo hi).
{ apply(witness_older_frame_preserves_layout start launch head bs ws lo hi).
- exact Older.
- exact Registry.
- exact(witness_cache_record_before_heap launch bs ws item Cache).
- exact End.
- destruct(proj2(proj2(proj2 Workspace)))as(nib & Binding & _);now exists nib. }
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit
(conj Cached(conj (conj Key(conj Alloc(conj Protected End)))RegistryAtHead)))))).
Qed.
End Qdtj.
