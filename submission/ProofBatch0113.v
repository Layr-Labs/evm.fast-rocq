From Candidate Require Import ProofBatch0112 ProofBatch0103 ProofBatch0061 ProofBatch0063 ProofBatch0054 ProofBatch0056 ProofBatch0052 ProofBatch0051 ProofBatch0065 ProofBatch0034 ProofBatch0013 ProofBatch0053 ProofBatch0026 ProofBatch0024 ProofBatch0000 ProofBatch0014 ProofBatch0015 ProofBatch0005 ProofBatch0042 ProofBatch0047 ProofBatch0022 ProofBatch0044 ProofBatch0018 ProofBatch0035 ProofBatch0095 ProofBatch0079 ProofBatch0104 ProofBatch0004 ProofBatch0072 ProofBatch0067 ProofBatch0105 ProofBatch0078 ProofBatch0062 ProofBatch0092 ProofBatch0080 ProofBatch0091 ProofBatch0003 ProofBatch0111 ProofBatch0057 ProofBatch0090 ProofBatch0023 ProofBatch0084 ProofBatch0016 ProofBatch0093 ProofBatch0077 ProofBatch0009 ProofBatch0070 ProofBatch0089 ProofBatch0074 ProofBatch0020 ProofBatch0036 ProofBatch0068 ProofBatch0076 ProofBatch0069 ProofBatch0071 ProofBatch0001 ProofBatch0043 ProofBatch0094 ProofBatch0075 ProofBatch0073 ProofBatch0046 ProofBatch0086 ProofBatch0066 ProofBatch0097 ProofBatch0098 ProofBatch0082 ProofBatch0007 ProofBatch0081 ProofBatch0096 ProofBatch0083 ProofBatch0055 ProofBatch0085 ProofBatch0027 ProofBatch0102 ProofBatch0101 ProofBatch0100 ProofBatch0060 ProofBatch0059 ProofBatch0028 ProofBatch0006 ProofBatch0099 ProofBatch0012 ProofBatch0045 ProofBatch0108 ProofBatch0041 ProofBatch0011 ProofBatch0058 ProofBatch0019 ProofBatch0109 ProofBatch0110 ProofBatch0088 ProofBatch0033 ProofBatch0064 ProofBatch0030 ProofBatch0037 ProofBatch0107.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.

Module QdBp.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdBo QbG0 Qlz QU5 QZd QagQ QaE QaA QbC QcP Q4B QatJ QcX Qcn QaS Qad Qdh Qdm Qb2 Qft Qcl QeG QG Qaf QJ Qaa Qac QN QT Qai QaN QaW QaQ QAY QtX Qdj Qcs.

Import QaKc.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem YiMk input ctxt s0 k lower b first fin rv
after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->
reached YaW b body first ->Yl first=Yl b ->
lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->
reached body first Yax after ->reached Yax after prepared post ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->
reached Ycq launch driver head ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->
YD launch child ->YjC launch child ->
YaR launch bs tx msg fence tab
(Yag(YR bs pl rows n bo arr tx log builder fence tab)packet stop) ->
exists ws lo hi item,
Y5G lo hi /\Yba start ws /\
lower<=clock head /\w2n bs<=scratchStart /\
YbR head bs ws item /\Yul head ws bs lo hi /\
Yp1 start head ws lo hi.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(Yn _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YN _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YjcX input ctxt s0 k first lower D Sys Early Prior Saved)
as(beacon & entry & ws & block & lo & hi & Visit & Site & InitFrame & Choice & Base & Workspace & FromEntry).
pose proof(YfZ start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other & tailfin & frame & Other & Tail & Cases).
assert(other=after).
{ apply(YLP first other after Cfirst).
- exact(Yn _ _ _ _ _ _ Other(YpP other)).
- exact(Yn _ _ _ _ _ _ At(YpP after)). }
subst other.
destruct Cases as[(Raised & finish & Exit)|(original & launched & item & Orig & Returns & End & Limit & Before & Bs & Cache & Forest & Registry)].
{ destruct(YaQG after post(YN _ _ Cfirst _ _ At)Prepared)as(mid & Normal).
congruence. }
pose proof(Yn _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(Yn _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(YaSs first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp & old & fresh & warm & Ptr & Align & Fit & BsBefore & TxBefore & Fence & Msg & Arr & Slot & _).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:YcR launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(YzY launch bs tx msg fence tab _
(YR bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W)Own). }
assert(PriorPlus:YC QG.entry_call start(lower+1))
by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(YgnP input ctxt s0 k first launch launch launched_child
lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt
Before RunLaunch Cache Forest Child Active Quiet Limit)
as(driver_entry & final & value & DriverAt & Exec & Same & Tables & Cached & Protected & Older).
assert(driver_entry=head).
{ apply(YVj first driver_entry head Cfirst).
- exact(Yn _ _ _ _ _ _ LaunchAt DriverAt).
- exact(Yn _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h & ls & fs & ws' & Heap & _ & Max & Block & Tx & Gap & Message & Table & Key & _).
assert(Alloc:YaG(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
assert(RegistryAtHead:Yp1 start head ws lo hi).
{ apply(YfjJ start launch head bs ws lo hi).
- exact Older.
- exact Registry.
- exact(YaeS launch bs ws item Cache).
- exact End.
- destruct(proj2(proj2(proj2 Workspace)))as(nib & Binding & _);now exists nib. }
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit
(conj Cached(conj(conj Key(conj Alloc(conj Protected End)))RegistryAtHead)))))).
Qed.
End QdBp.

Module QbHc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaA Qb2 QT Qax QbC QdBp QaE Qbi QaQ Qai QeG Qaf QJ Qcn Qac QcP QbG Qcl Qft Qaa QN QG QZd QcX.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Example no_driver_in_preparation:excludes_site driver_mark outside_driver preparation=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YaU1 {F}(en head:state 64 F):
code en=Yi ->reached Yax en driver head ->
exists post,reached Yax en prepared post.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(q & u & Step & Rest)];[discriminate Bad|].
change(child_run(Seq panLang.Skip(Seq preparation prepared))en q u)in Step;destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> & Skip)].
{ destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(q & u & Bad & _)];[discriminate Bad|inversion Bad]. }
rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Ya5 _ _ _ _ Rest)as[(Bad & _)|(q & u & Edge & Fin)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> & Run)].
- pose proof(YaT driver_mark outside_driver(proj1 driver_unique_tables)preparation en driver head C no_driver_in_preparation Fin)as Bad;discriminate Bad.
- exists u;change(reached(Seq panLang.Skip(Seq preparation prepared))en prepared u).
eapply reached_child;[|apply seq_right_run;exact Run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.

Theorem YftH input ctxt s0 k lower b first fin rv
after launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->
reached YaW b body first ->Yl first=Yl b ->
lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->
reached body first Yax after ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->
reached Ycq launch driver head ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->
YD launch child ->YjC launch child ->
YaR launch bs tx msg fence tab
(Yag(YR bs pl rows n bo arr tx log builder fence tab)packet stop) ->
exists ws item,YbR head bs ws item /\Yba start ws.
Proof.
intros D start U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YaU1 after head(YN _ _ C _ _(Yn _ _ _ _ _ _ Beacon(Yn _ _ _ _ _ _ Call At)))
(Yn _ _ _ _ _ _ Launch Head))as(post & Prepared).
destruct(YiMk input ctxt s0 k lower b first fin rv
after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop
D U P Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own)
as(ws & lo & hi & item & _ & Work & _ & _ & Cache & _).
exists ws,item;exact(conj Cache Work).
Qed.
End QbHc.

Module Qc31.
Import Qlj.
Import QcGU QZd.
Import Qbb7 QaMV Qa5r Qan.
Import QbpN QfR.
Import Qbuh Qn8 Quz QZ Qi4.
Import QbnA Q6F Q4N.
Import QapK QU.
Import QE4 QRO.
Import QaN QCm.
Import QlT Qeu.
Import QbS8.
Import Qj2 QaSD.
Import Qqx.
Import Qb97.
Import Qpb Qafz Qa5.
Import QnJ.
Import QcJO Qazm Qcj.
Import Q8w.
Import Qho.
Import QbOA.
Import Qcin.
Import Qcim.
Import Qb96.
Import QdA QbXQ Qy9.
Import Qcs9 QbJV.
Import Qcs8.
Import Qcs7.
Import Qcy.
Import QaCh Qazo Qpx QTj Qbj.
Import QbGD QatP.
Import Qr2 Qbur.
Import QaJM QCo QB8 Qah Qew QbM.
Import QadT Qaws Qalw.
Import Q9R.
Import Qad7 QJO QbPi QaDs.
Import QauF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbC QcP Qas QeG Qcl Qai QbR QbJ Qft QY QaQ QU QaE Qac QN QT QJ QG.
Import Qrk.
Import Q8L QcbD QbS7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qava.
Import QbzW QaQ Qcl.
Import QaaO Q7u.
Import Qbur QuV Qa1 QaK Qoc Qh8 Qa1R.
Import QN.
Import QaDs Qft.
Import Qb2.
Import Qbz4.
Import QsV.
Import Q4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QG Qac QT QJ QbR.
Open Scope N_scope.
Import QaA QY Qas QbC QU QbJ QhO Qcg QfG QJ.
Import alignment.
Import Qvv Qfn Qai.
Import panLang.
Import Qvv.
Import QKU.
Import Qad.

Import QwS QAk QsV QaR.
 

Import Qyv.
Import Qvu.
Import Qrk Qai.
Import QwY.
Import list.
Import pan_commonProps.

Import Qad.
Import Qv9 QaA.
Import QU QT QJ QY.
Import QaR.
Import Qas.
Import Base.
Import words alignment.
Import QT QU Qac QJ Qad.


Import QbC QaA.
Import QG.
Import Qfn QhO Qas.
Import QsV.
Import QavT.


Import QwS QaR.
Import QqW.
Import QwY Qvv.
Import Qvu QtB QrX.
Import Qyv QY.
Import QaBI QuV Qoc QlT Q4N Qv9 Qeu.
Import Qr3.
Import QOo Qabe QbJ Qrk.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).


Import QaB QcbI QcbJ.
 
Import QaCi QbPi Qaf QUZ Qdm QbW0 QafC Qb7 Qan QQ QG Qaa Qac Qab.
Import Qaj Qb2R QcO Quf Qbf8 QaW.
Import QbnH Qau QacD Qb4f QbKr QbKs QtA QaT QaO QZ Qaq.
Import QcbK QB8 QbJB.
Import QbGC Qbur.
 
Import QbC7 QiF BBCopy QcJ4 QjJ QEd Qcah QcJ5 QbJ3 Qa6Y Qakg Qni QbM.
Import QcJ6 Qb3o.
Import Qcvw QET Qj2 QU.
Import QbGB.




Definition YceZ:list N:=
[71;84;85;160;161;162;163;164;240;241;242;244;245;250;255].

Lemma Yfsp v:List.In v YbUo ->~(v=49 \/ v=63 \/ v=59 \/ v=60) ->List.In v YceZ.
Proof.
intros I No.
assert(Check:forallb(fun n=>existsb(N.eqb n)(49::63::59::60::YceZ))YbUo=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check v I)as In.
apply existsb_exists in In as(n & Member & E);apply N.eqb_eq in E;subst n.
destruct Member as[<-|[<-|[<-|[<-|Rest]]]];tauto.
Qed.




Import QbHc.
End Qc31.

Module QcJ8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import QaA QbHc QcbD QCm QcIk Qvg Qb2 Qas QT Qah QU Qau QR6 QbC QaDp QaBA QuV QaE Qaj QaN QaD QacC QQ QaQ Qai QeG Qaf Qc1 QJ Qac QcP Qcl Qft Qaa Q6C QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Theorem YcIy input ctxt s0 k lower b first fin rv
after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->
reached YaW b body first ->Yl first=Yl b ->
lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->
reached body first Yax after ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->
reached Ycq launch driver head ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->
YD launch child ->YjC launch child ->
YaR launch bs tx msg fence tab
(Yag(YR bs pl rows n bo arr tx log builder fence tab)packet stop) ->
Ya b(strlit "pl")pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+72<=w2n fence ->
YjE head bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab(w2n packet+96) ->
exists kb,w2n kb+128<=w2n pl /\
(forall p x,reached driver head p x ->FLOOKUP(globals x)Yd2=Some(ValWord kb)) /\
storage_layout start head bs pl rows n bo arr tx log buf address msg fence tab(w2n packet+96)kb.
Proof.
intros D start builder U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YaU1 after head(YN _ _ C _ _(Yn _ _ _ _ _ _ Beacon(Yn _ _ _ _ _ _ Call At)))
(Yn _ _ _ _ _ _ Launch Head))as(post & Prepared).
destruct(YeRz input ctxt s0 k lower b first fin rv
after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop
D U P Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own)
as(ws & lo & hi & item & _ & Work & _ & _ & Cache & Forest & Placed).
pose proof(Yn _ _ _ _ _ _ Beacon Call)as Sys.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Launch Head))as Path.
assert(Cut:lower<=clock b)by(pose proof(YaH _ _ _ _ Call);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(beacon_world_floor input ctxt s0 k b lower pl driver head D U P Beacon Cut Local
(Yn _ _ _ _ _ _ Call Path))as(other & Slot & End).
rewrite(proj1 Cache)in Slot;injection Slot as <-.
pose proof(proj2(YazN input ctxt s0 k b lower pl D U P Beacon Cut Local))as Early.
assert(M:mapped start)by exact(conj C(Qaj.YQ guestAst _ s0 D)).
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call first).
{ eapply reached_child;[exact Sys|rewrite YEk;constructor]. }
destruct(YFL start first Qc1.fresh_tx_call M
(Qau.Yad guestAst _ s0 D)ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:forall p x,reached driver head p x ->FLOOKUP(globals x)Yd2=Some(ValWord kb)).
{ intros p x Visit;rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _ C _ _ Sys)Keep
(Yn _ _ _ _ _ _ Path Visit)));exact Ksys. }
pose proof(Early kb Init)as Kpl.
exists kb;split;[exact Kpl|split;[exact Key|]].
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & Tables & _) & _).
exact(Ylmp start head bs pl rows n bo arr tx log buf address msg fence tab(w2n packet+96)
kb ws item Cache Work Placed ltac:(lia) (Key _ _(reached_root _ _))ltac:(lia)Tables Live PL BL LT LB BF).
Qed.
End QcJ8.

Module QdBq.
Import Qbb7 QaMV Qa5r Qan.
Import QbC.
Import QcXH.
Import Qh8 Qr2 QaCh Qa1R QaD.
Import Parameters.
Import Qoc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qep Qup QIh QqQ Qoq Qa1 QU QY QcP QaA Qas QbM Qad Qah Qac QN QJ Qaf QQ.
Import Qtj Q9R QauF Qap Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qblq QaVb QaCi Qab Quf QB8 Qew Qah QIh Qup QaK Qa1 QaQ.


Import QcO QqQ QY.
Import Qbes Qeu QlT QZ QtA.
Import QaJM QaR QcFq QcFi.
Lemma YkfY {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev rec(op:word 8):
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped x ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 x ev rec ->
Yer x op ->eval x Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,x)=(None,y) ->G x ->G y.
Proof.
intros G Mx Fr Small Gap St Price Fetch E((Tables & Catalog & Storage) & Orders).
pose proof Tables as(hp & os & fs & ws & H & A & Max & _).
destruct(YEK x y ev rec hp op Price Fetch Mx Fr Small Gap St H Max E)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
destruct(Yegx x y hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns
Mx Dom Byte Keys H Words(fun _ _ W=>or_introl W)Tables Catalog)as(T' & C').
split;[|exact(YbX8 head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Words Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(Ycgi x y bs tx buf arr msg fence first owns Tables Storage Dom Byte).
- intros h P;unfold Yo;rewrite Keys by(cbn;tauto);exact P.
- exact(Yao _ _(proj1 system_keeps_builder_globals)(Yz,x)(proj1 Mx)ProofBatch0079.QauF.dispatch_keeps_storage_name _ _ E).
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as <-;exact(Words a L).
Qed.
End QdBq.

Module QdBr.
Import Qlj.
Import Qcs Qdj.
Import QaDT QhR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qig QcH QbOB Qqx QnJ Qto Quy Qas QT Qoq Qep Qah QIh QU QR6 QaK Qa1 Qbj Qap Qca Qox QbE QdL Qa5 QQ Qup QaQ Qcy Qab QaC QcO Qcf Qaf QJ Qcn Qac Quf Qblq Qaa Q6C QN Qaq QG Qad QcX.
Import Qciq QbJZ QuW.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Import BBCopy Qqx Qbib QiF Qtj QCm QbGB Qas QT Qan QuV QaK QaE QaD Qpb QQ QaQ Qai QcO QJ Qaa QN QG Qaz QdZ.
Import QbXV Qvg Qr3 Qhk QyH Q6C QR6 Qi7.
Import Qb3s QcZm QcZn QvN QJf QCE Qjf.
Import HostMemory.

Import QcZo Qeu QcZp QcZq QbC7 QjJ Qj2 Qakg Qho Qih.
Import QaCh Qcto QcZr QcZt QcZy Qvh.
Import Q8y.
Import ListNotations.
 
Theorem YiK0 input ctxt s0 k lower cut sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yq7 head cut ->
w2n YF<=w2n pl ->Ya9 start pl ->Yho start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n(YE bs)+64<=w2n log ->YKG start pl ->w2n kb+128<=w2n pl ->
(forall p x,reached driver head p x ->FLOOKUP(globals x)Yd2=Some(ValWord kb)) ->
let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
C head ->
forall Aux:state 64 HostMemory.HostMemory->Prop,Aux head ->
(forall x y,Yl y=Yl x ->Aux x ->Aux y) ->
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->cut<clock b ->YWt head a b ->YbGS head a b ->~YaEe a ->
~Ya b(strlit "go")(n2w 0) ->YbtN head(fun x=>C x /\Aux x)a b ->C a ->Aux a ->C b /\Aux b) ->
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->cut<clock b ->YWt head a b ->YbtN head(fun x=>C x /\Aux x)a b ->C a ->Aux a ->Aux b) ->
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->cut<clock b ->YWt head a b ->Ypr(w2n op)=false ->storage_pending a op ->
(w2n op=71 ->~selfbalance_ready a bs tx) ->
(160<=w2n op<=164 ->~YaZU a /\~YaIi a bs pl rows n bo arr tx log buf address msg fence first lo) ->YbtN head(fun x=>C x /\Aux x)a b ->C a ->Aux a ->Aux b ->
(w2n op=84 /\G a /\YbQY a bs tx pl) \/
(w2n op=85 /\G a /\YbJR a bs pl) \/
(w2n op=93 /\YbT a tx) \/C b) ->
forall x,QbE.driver_prefix head x ->cut<clock x ->Yal Yap x=true ->(C x /\Aux x) /\layout_trace head(fun y=>C y /\Aux y)x.
Proof.
intros D start G builder main M Base U P Sys Path Time LeCut Prior Credit Sponge Nib Digits PL Before After O BA Low Older Above Packet KeyGap Early Kpl Stable C Seed Aux Initial Transport Finish Step Other.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Path))as Mh.
assert(Move:forall x y,Yl y=Yl x ->C x ->C y).
{ intros x y;exact(YiR start x y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
assert(All:forall x,QbE.driver_prefix head x ->cut<clock x ->reached driver head Ycc x /\layout_trace head(fun y=>C y /\Aux y)x /\(Yal Yap x=true ->C x /\Aux x)).
2:{ intros x Pr Bound On;destruct(All x Pr Bound)as(_ & Trace & Now);exact(conj(Now On)Trace). }
intros x Pr.
induction Pr as[|u v Past IH On Iter];intro Bound.
- split;[apply YasN|split;[constructor|];intro;split;[exact(Move head(YcY head)eq_refl Seed)|exact(Transport head(YcY head)eq_refl Initial)]].
- destruct(YeF u On)as(w & Guard & NZ & Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At & Trace & Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
split;[exact(layout_next head(fun y=>C y /\Aux y)u v Trace Past On(Live On)Iter)|].
intro Again.
assert(Origin:forall a b,Yl a=Yl(dec_clock u) ->Yl b=Yl v ->
clock b=clock v ->YWt head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On);destruct Live as(Live & Companion).
destruct(Ya5x driver head _ v(YN _ _(proj1 Mh)_ _ Inside)Inside Iter)
as[(mid & fin & Site & Select & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
+ assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(YeF _ Again)as(ww & Test & Pos & _).
pose proof(YcI(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Test;rewrite Go in Test;injection Test as <-;contradiction Pos;reflexivity. }
assert(Continue:C fin /\Aux fin).
2:{ split;[eapply(Move fin);[reflexivity|exact(proj1 Continue)]|eapply(Transport fin);[reflexivity|exact(proj2 Continue)]]. }
assert(MidClock:clock mid<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Select)as Ck;change(clock mid<=clock u-1)in Ck;lia. }
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl)
(ex_intro _ u(conj Past(conj On(conj Frame(conj(N.le_trans _ _ _ Clock(N.le_sub_l _ _))MidClock))))));[|exact Go|exact(ex_intro _ u(conj Trace(conj On(conj Frame Strict))))|exact(Move u mid Frame Live)|exact(Transport u mid Frame Companion)].
intros(Kind & Clean);apply Go.
assert(Epi:forall ep,evaluate(Qep.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ destruct Clean as[Ok|(z & Snap & Count)];intro ep;[exact(YbcC mid ep(YN _ _(proj1 Mh)_ _ Site)Ok)|exact(Ya6g mid ep z(YN _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(Ycnv mid fin Done Epi Kind End)as(ep & Same & Exit).
exact(Yatr ep fin Exit).
+ set(a:=Ybj(Ya2(dec_clock u))pc)in *.

destruct(YQv a out Body)as(op & Fetch).

assert(Ca:C a)by exact(Move u a eq_refl Live).
pose proof(Origin a out eq_refl eq_refl eq_refl)as Orig.
pose proof(Transport u a eq_refl Companion)as Aa.
pose proof(Step a out op Site Fetch Body Bound Orig(ex_intro _ u(conj Trace(conj On(conj eq_refl Strict))))Ca Aa)as Ao.
split.
2:{ eapply(Transport out);[reflexivity|exact Ao]. }
eapply(Move out);[reflexivity|].
assert(Funding:Yut start head a lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,u;refine(conj _(conj Past(conj On(conj _(conj eq_refl(conj Prior Credit))))));lia. }
pose proof(YoT bs pl rows n bo arr tx log builder msg fence first(dec_clock u)a eq_refl
(proj2(proj2(Prior u Past On ltac:(lia)))))as Joint.
destruct(Ypr(w2n op))eqn:Test.
* destruct Joint as(_ & (ev & rec & ca & cb & Fr & Lo & Gap & Stack & _) & _).
exact(YhGS start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op
(path_mapped _ _ _ _ Mh Site)Fr Lo Gap Stack Test Fetch Body Before After Ca).
* destruct(classic((YjQ op \/w2n op=92) \/Yl4 a(w2n op)))as[Read|Rest].
{ exact(Ykum input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb op
D M Base U P Sys Path Site Time Funding Joint Sponge Digits PL Before After KeyGap Early Fetch Body Read Ca). }
destruct(N.eq_dec(w2n op)64)as[Hash|NoHash].
{ destruct Joint as(_ & (ev & rec & ca & cb & Fr & Lo & Gap & Stack & _) & _).
unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YhMh start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec
M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Path Site))Fetch Fr Lo Gap Stack Body Before After Ca). }
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Account|NoAccount].
{ exact(Yhvy input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb(w2n op)
D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint KeyGap Account Ca). }
destruct(N.eq_dec(w2n op)60)as[CopyCode|NoCopy].
{ unfold w2w in Fetch;rewrite CopyCode in Fetch.
exact(YiHa input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint KeyGap Ca). }
assert(Choice:C out \/storage_pending a op).
{ destruct(classic(Yer a op))as[Price|NoPrice].
- destruct Joint as(_ & (ev & rec & ca & cb & Fr & Lo & Gap & Stack & _) & _).
pose proof(path_mapped _ _ _ _ Mh Site)as Ma.
left;exact(YgGD start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op
Ma Fr Lo Gap Stack Price Fetch Body(YeS1 a out ev rec op Ma Fr Stack Price Fetch Body)Before After Ca).
- right;split;[exact NoPrice|apply(Ylln _ NoAccount NoCopy)].
destruct(N.eq_dec(w2n op)93)as[Transient|NoTransient];[now left|right].
destruct(YpZ u a(Credit u Past On ltac:(lia))eq_refl)as(_ & _ & Safe).
refine(YevN a _ NoTransient _ Safe).
apply(YaCs a _(fun Mem=>Rest(or_intror Mem))).
exact(Yabd a op(fun Ar=>Rest(or_introl(or_introl Ar)))NoHash
(fun T=>Rest(or_introl(or_intror T)))NoPrice). }
destruct Choice as[Done|Pending];[exact Done|].
destruct(classic(160<=w2n op<=164 /\YaIi a bs pl rows n bo arr tx log buf address msg fence first lo))as[(Range & Logs)|NoLog].
{ exact(YjxQ start sys head a out lower(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo kb
M Base U P Sys Path Site Time Funding Range Fetch Body After Logs Ca). }
assert(Missing:160<=w2n op<=164 ->~YaZU a /\~YaIi a bs pl rows n bo arr tx log buf address msg fence first lo).
{ intros Range;split;intro ProofLog;apply NoLog;split;try exact Range;[apply YdVE;exact ProofLog|exact ProofLog]. }
destruct(classic(w2n op=71 /\selfbalance_ready a bs tx))as[(SelfCode & SelfReady)|SelfMiss].
{ unfold w2w in Fetch;rewrite SelfCode in Fetch.
exact(Yk52 input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint SelfReady Ca). }
pose proof(Stable _ _ Site)as Key.
destruct(Other a out op Site Fetch Body Bound Orig Test Pending(fun Eq Rdy=>SelfMiss(conj Eq Rdy))Missing(ex_intro _ u(conj Trace(conj On(conj eq_refl Strict))))Ca Aa Ao)as[(Code & Ga & Target)|[(Code & Ga & Target)|[(Code & Fields)|Else]]];[| | |exact Else].
3:{ unfold w2w in Fetch;rewrite Code in Fetch.
destruct Joint as(_ & (ev & rec & ca & cb & Fr & Lo & Gap & Stack & _) & _).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R;cbn in Time;pose proof(evaluate_clock _ _ _ _ R);lia. }
exact(YlDG input ctxt s0 k sys a out ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb
D M Base Sys(Yn _ _ _ _ _ _ Path Site)Cut U P After Fr Gap Lo Stack Fields Key Kpl PL Ca Fetch Body). }
2:{ change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Code in Fetch.
exact(YlhU input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Site Time Funding Joint Sponge Nib PL Before After O BA Low KeyGap Early Fetch Body Ga Key
(proj2(proj2(proj1(proj1 Joint))))Older Above Packet Target Ca). }
change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Code in Fetch.
exact(Yld7 input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Site Time Funding Joint Sponge Nib PL Before After ltac:(lia)BA ltac:(lia)KeyGap Early Fetch Body Ga Key ltac:(lia)Target Ca).
Qed.
End QdBr.

Module Qc32.
Import Qc1Z Qto Qc6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qqx QiF Qtj QCm QnJ QbS7 Q8L Qb3s Qvg Q8y QcJ8 Qb2 Qas QY QT QU Qau QR6 Qjf QbC Qan QuV QaK Qa1 Qbj QaE Qaj QaN QaD QbE Qa5 QQ QaQ Qai QeG QJ Qac QcP Quf Qcl Qft Qaa QN Qih QG Qaz Qeu QdZ.
Import Qj2 Qciq QbJZ QuW.
Import Qpa QbC7.
Import QdBq QcO Qab.
Import Qpb QaCh.
Import QdBr QbDo QaW.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Import Parameters.


Import SourceSemantics.

Import HostMemory.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem Yfun input ctxt s0 k lower cut b first fin rv
after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address cell dir floor dst(Extra:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->
reached YaW b body first ->Yl first=Yl b ->
lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->
reached body first Yax after ->
reached Yax after Ycq launch ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->
reached Ycq launch driver head ->
evaluate(driver,head)=(Some(panSem.Return ret),last) ->
YD launch child ->YjC launch child ->
YaR launch bs tx msg fence tab
(Yag(YR bs pl rows n bo arr tx log builder fence tab)packet stop) ->
Ya b(strlit "pl")pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+72<=w2n fence ->
YjE head bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab(w2n packet+96) ->
Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->w2n msg+40<=scratchStart ->
let lo:=w2n packet+96 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop in
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence tab lo cut ->
Yq7 head cut ->
w2n YF<=w2n pl ->Ya9 start pl ->Yho start pl ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n(YE bs)+64<=w2n log ->
G head ->
(forall kb,w2n kb+128<=w2n pl ->
(forall p x,reached driver head p x ->FLOOKUP(globals x)Yd2=Some(ValWord kb)) ->
let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb in
let Active:=fun x=>Yce x /\YjE x bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo in
C head ->
(forall a b p,reached driver head p a ->cut<=clock b ->
YbtN head(fun x=>C x /\G x)a b ->C a ->G a ->Extra a) /\
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->cut<clock b ->YWt head a b ->YbGS head a b ->~YaEe a ->
~Ya b(strlit "go")(n2w 0) ->YbtN head(fun x=>C x /\G x)a b ->C a ->G a ->Active a ->C b /\G b) /\
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->cut<clock b ->YWt head a b ->~Yer a op ->Extra a ->C a ->G a ->Active a ->
G b) /\
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->cut<clock b ->YWt head a b ->Ypr(w2n op)=false ->storage_pending a op ->
(w2n op=71 ->Yban head a msg /\~selfbalance_ready a bs tx) ->
(160<=w2n op<=164 ->~YaZU a /\~YaIi a bs pl rows n bo arr tx log buf address msg fence tab lo) ->YbtN head(fun x=>C x /\G x)a b ->C a ->G a ->Active a ->G b ->
w2n op<>93 ->
(w2n op=84 ->Yban head a msg /\~YbQY a bs tx pl) ->
(w2n op=85 ->Yban head a msg /\~YbJR a bs pl) ->C b)) ->
(forall z,QbE.driver_prefix head z ->Yal Yap z=true ->cut<clock z ->
G z /\Extra z /\YMI start(Yl z)bs pl rows n bo arr tx log builder msg fence tab) /\
(cut=lower ->
((forall x,reached driver head Yz x ->Extra x) /\ (forall z,QbE.driver_prefix head z ->Yal Yap z=true ->G z /\YjE z bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo)) /\
(forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->
Yce y /\YjE y bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo)).
Proof.
intros D start builder U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live
To End Fit lo G LeCut Prior Credit Sponge Nib Digits O BA Low Older Above Packet KeyGap Initial Steps.
destruct(YcIy input ctxt s0 k lower b first fin rv after launch launched_child head last ret child
bs pl rows n bo arr tx log buf msg fence tab packet stop address D U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live)
as(kb & Kpl & Stable & Seed).
destruct(Steps kb Kpl Stable Seed)as(Recover & Finish & Advance & Other).
assert(Code0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj Code0(Qaj.YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Beacon Call)as Sys.
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Launch Head))as Path.
assert(Cut:lower<=clock b)by(pose proof(YaH _ _ _ _ Call);pose proof(evaluate_clock _ _ _ _ Run);lia).
pose proof(proj2(YazN input ctxt s0 k b lower pl D U P Beacon Cut Local))as Early.
assert(Bound:lower<=clock(snd(evaluate(body,first))))by(rewrite Run;exact Time).
assert(Msg:w2n pl<=w2n msg).
{ pose proof Live as(prior & (rn & L & _ & _ & _ & _ & Tables & _) & _).
destruct Tables as(hp & old & fresh & warm & _ & _ & _ & BT & TF & FM & _);lia. }
assert(Operands:forall x,~Yban head x msg ->YbQY x bs tx pl /\YbJR x bs pl).
{ intros x Same;destruct(YcEA head x msg Same)as(Link & Eq).
split;intros ev Active;exists msg,dst;split;[exact Msg| |exact Msg|];split;[exact Fit| |exact Fit|];
split;[exact(Link ev Active)| |exact(Link ev Active)|];split;[rewrite Eq;exact To|now left|rewrite Eq;exact To|exact End]. }
assert(Active:forall x y,cut<clock y ->YWt head x y ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb ->
Yce x /\YjE x bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo).
{ intros x y BoundY(pre & next & Pr & On & _ & _ & Eq & _ & _ & Lt)
(ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor).
split.
- destruct(YoT bs pl rows n bo arr tx log builder msg fence tab(dec_clock pre)x Eq
(proj2(proj2(Prior pre Pr On ltac:(lia)))))as(_ & (ev & rec & ca & cb & Fr & Small & Gap & St & _) & _).
exists ev,rec;exact(conj Fr(conj Small(conj Gap St))).
- exists prior;split;[exists rn,items;exact State|exact Floor]. }
assert(Prefix:forall x,QbE.driver_prefix head x ->cut<clock x ->Yal Yap x=true ->
(storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb /\G x) /\
layout_trace head(fun z=>storage_layout start z bs pl rows n bo arr tx log buf address msg fence tab lo kb /\G z)x).
{ intros current Pr Cut0 On;refine(YiK0 input ctxt s0 k lower cut first head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence tab address lo kb
D M(Qau.Yad guestAst _ s0 D)U P Sys Path Bound LeCut Prior Credit Sponge Nib Digits PL BL LT O BA Low Older Above Packet KeyGap Early Kpl Stable Seed G Initial
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop)_ _ _ current Pr Cut0 On).
{ intros x y Site Done R T Orig FOrigin NS Go History Cx Gx.
exact(Finish x y Site Done R T Orig FOrigin NS Go History Cx Gx(Active x y T Orig Cx)). }
{ intros x y op Site Fetch Body T Orig Hx Cx Gx.
destruct(classic(Yer x op))as[Price|Nonpriced].
{ destruct(Active x y T Orig Cx)as((ev & rec & Fr & Small & Gap & St) & _).
exact(YkfY head x y bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop ev rec op
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Path Site)))
Fr Small Gap St Price Fetch Body Gx). }
exact(Advance x y op Site Fetch Body T Orig Nonpriced(Recover x y _ Site(N.lt_le_incl _ _ T)Hx Cx Gx)Cx Gx(Active x y T Orig Cx)). }
intros x y op Site Fetch Body T Orig Test Pending Self Missing History Cx Gx Gy.
assert(Changed:w2n op=71 ->Yban head x msg /\~selfbalance_ready x bs tx).
{ intro Code;split;[|exact(Self Code)].
apply NNPP;intro Same;apply(Self Code).
exact(YgYE head x bs msg dst To End Fit tx(YcEA head x msg Same)). }
destruct(N.eq_dec(w2n op)93)as[Code|Not93].
{ right;right;left;exact(conj Code(proj2(proj1(proj2 Gx)))). }
destruct(classic(w2n op=84 /\YbQY x bs tx pl))as[(Code & Target)|Not84].
{ left;exact(conj Code(conj Gx Target)). }
destruct(classic(w2n op=85 /\YbJR x bs pl))as[(Code & Target)|Not85].
{ right;left;exact(conj Code(conj Gx Target)). }
right;right;right;apply(Other x y op Site Fetch Body T Orig Test Pending Changed Missing History Cx Gx(Active x y T Orig Cx)Gy Not93).
- intro Code;split;[apply NNPP;intro Same;exact(Not84(conj Code(proj1(Operands x Same))))|intro Target;exact(Not84(conj Code Target))].
- intro Code;split;[apply NNPP;intro Same;exact(Not85(conj Code(proj2(Operands x Same))))|intro Target;exact(Not85(conj Code Target))]. }
split.
{ intros z Trace On High.
destruct(Prefix z Trace High On)as((Cz & Gz) & History).
pose proof(Ycf head z Trace)as Site.
refine(conj Gz(conj _(layout_head_cache start z bs pl rows n bo arr tx log buf address msg fence tab lo kb(Stable _ _ Site)Cz))).
exact(Recover z(set_clock cut z)_ Site(N.le_refl _) (ex_intro _ z(conj History(conj On(conj eq_refl High))))Cz Gz). }
intros ->.
split.
{ split.
2:{ intros z Trace On.
pose proof(YdbP head z lower(N.le_trans _ _ _ Bound(YaN _ _ _ _ Path))Trace On)as High.
destruct(Prefix z Trace High On)as(((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor) & Gz) & _).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
intros x Site;destruct(Ydxh start first head x lower M Sys Path Site Bound)as(pre & Pr & On & CutPre & FramePre).
destruct(Prefix pre Pr CutPre On)as((Cp & Gp) & Trace).
refine(Recover x(set_clock lower x)_ Site(N.le_refl _) (ex_intro _ pre(conj Trace(conj On(conj FramePre CutPre))))_ _).
- exact(YiR start pre x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT FramePre Cp).
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop pre x FramePre Gp). }
intros x y Site Eval.
destruct(YfcJ start first head x y last ret Code0 Sys Path Drive Site Eval)
as(z & Trace & On & Eq & Clock).
assert(High:lower<clock z).
{ apply(YdbP head z lower);[|exact Trace|exact On].
exact(N.le_trans _ _ _ Bound(YaN _ _ _ _ Path)). }
destruct(YoT bs pl rows n bo arr tx log builder msg fence tab(dec_clock z)y(eq_sym Eq)
(proj2(proj2(Prior z Trace On High))))as(_ & (ev & rec & ca & cb & Fr & Small & Gap & St & _) & _).
split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St)))|].
destruct(YiR start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT(eq_sym Eq)
(proj1(proj1(Prefix z Trace High On))))as(ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor).
exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qc32.

Module QdBs.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qcar QbpB Qctr QbwD Qqx QcHt Qbib QaDB Qf3 Q1H QiF QaUz Qart Qvg Qas QT Qan QatP QoU QaK QaE QuH QaD Qpb QQ QaQ Qbp Qai QJ Qaa QaR QN QG Qaz.
Import Qa05 QqM.
Import QaDT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem YhuL input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n(YE bs)+64<=w2n log ->(op=49 \/op=63 \/op=59) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint KeyGap Kind
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live) ((Res & Pack) & Clear & Capacity).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YdiM input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt & Ct).
destruct(YbBD input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Buf Fetch Call)as(((Xt & _) & _) & _).
pose proof(proj1(proj1 Xt))as(Et & _).
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(KeepCap:forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{
intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
exact(YbTf input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(Y6a s t ev rec Fr Full KeepCap)as Stable.
assert(Transfer:forall b len,YcJ t ev b len ->
(exists owns,YZ s bs tx msg fence first owns /\owns b len) ->
exists owns,YZ t bs tx msg fence first owns /\owns b len).
{ intros b len Alloc Owned.
destruct Owned as(owns & Rt & O).
destruct(Yd7g input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo L0
D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Before After KeyGap Live Fetch Call owns Rt)
as(more & T & Add).
exists more;exact(conj T(Add b len O)). }
split;[split|split].
4:{ exact(YaML s t ev rec E Id Capacity Fr Full KeepCap). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
refine(conj _(Transfer _ _ Alloc _));destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(owns & Rt & O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
+ destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
+ rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items & Rows & Apart).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact(Yd7h input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items
D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Before After KeyGap Rows Fetch Call).
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End QdBs.

Module QdBt.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh Q2Q Qcap QciD Qqx Qbib QaDB Qf3 Q1H QiF QaUz Qart Qbzy Qvg Qas QL4 QT Qan QatP QoU QaK QZ Qf7 QaE QuH QaD Qpb QQ QaQ Qbp QqM Qai QJ Qaa QaR QN QG Qaz.
Import Qa05.
Import QaDT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem YiG7 input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w 60)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n(YE bs)+64<=w2n log ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint KeyGap
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live) ((Res & Pack) & Clear & Capacity).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YduD input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt & Ct).
destruct(YbGv input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call)as(((Xt & _) & _) & _).
pose proof(proj1(proj1 Xt))as(Et & _).
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
YeG s t bs tx msg fence first /\memory t x=memory s x).
{ intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(YxU s ev rec hp x(Yev s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(YbYK input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x
D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After
(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(Y6a s t ev rec Fr Full(fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:YeG s t bs tx msg fence first).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj1(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
split;[split|split].
4:{ exact(YaML s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns /\owns data(8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items & Rows & Apart).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact(Yesg input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items
D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After Rows).
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End QdBt.

Module QdBu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaAl Qkh Qa1V QDj QY QT Qke Qan Qaj Qm4 Qhk QaV Qp1 QdN Qeg QyH QQ Qa6 QbS Qgf Qab Qai QJ QaW Qaa QN QkW Qank QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem Yk6f input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yel ev rec addr ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n Yy<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->YdQ en bs tx target) ->
let P:=fun s=>Ykc h s bs tx msg fence first ev rec addr /\rj_inv h ev rec tail l bs tx msg fence first s /\
Yee s bs pl rows n bo arr tx log builder msg fence first /\
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Clear N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(YbPA body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Rows & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_frame h x y _ _ _ _ _ _ _ _ F Rows)|].
exact(conj(Yi0 x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(Yjw x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yix x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Rows & J & Ix & L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_stack stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)|].
exact(conj(YsC x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(Yqa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Rows & J & Ix & L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:YdQ en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YaIo en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
destruct(Y4R input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg & High).
split.
{ destruct Rows as(R & Cell).
exact(conj(YpL h en z _ _ _ _ _ R Reg)
(YMg en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Cell(proj1(proj1 Jz))High)). }
split;[exact Jz|].
exact(Yaiy input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QdBu.

Module QdBv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qaa3 QDj QdBu QY QT QU Qke QeO Qel Qan QaK Qaj Qm4 Qhk QaV QhE Qp1 QdN Qeg QQ Qa6 QbS Qbp Qgf Qv3 Qab Qai QaH QJ Qac Qag Qni QiU Qaa QN QEZ QG Qay QhH Qad Qae.
Open Scope N_scope.
Import ListNotations.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem Yk57 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(forall h,reached main sys body h ->Yl h=Yl s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->YdQ en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
Yel ev rec addr ->Yen ev rec addr ->cellP s ev rec addr(memory s addr) ->
YeG s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=71).
assert(Byte:List.In op Yz4)by(now left).
set(en:=YaY s(n2w op)).
pose proof(Yis _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(Ytm op))h ->
Yl h=Yl s ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
Ykc s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(Yjw s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_ & Ih).
pose proof(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.

change(reached main sys(Yh guestFn_op_selfbalance)h)in Site.
change(evaluate(Yh guestFn_op_selfbalance,h)=(r,y))in Run.
destruct(Yi0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(Bh:Ykc h h bs tx msg fence first ev rec addr).
{ split;[intros owns Q;exists owns;auto|rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)]. }
destruct(Yk6f input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr
D Sys Site U V Time Floor Order Clear N Lim Ch Th(TK h Site Eq)
(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(proj2 LF))))Run Good)as((Reg & Cy) & Jy & _).
split;[|now rewrite Mem in Cy].
refine(YpL s h y _ _ _ _ _(Yt6 s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ykc s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main sys en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main sys en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z & j & Work & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(Reg & _ & _ & Keep).
split;[exact(Yt6 s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg & Lz & _ & Az);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(Yt6 s u t _ _ _ _ _ End _).
refine(YpL s z u _ _ _ _ _ Reg _).
destruct(YsT entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(YsX z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QdBv.

Module QdBw.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh Qqx Qbib QaDB Qf3 Q1H Qj2 QiF QaUz Qart QdBv Qc1Y QaRV QcGO Qvg Qas QL4 QT Qan QatP QoU QaK QZ Qf7 QaE QuH QaD Qpb QQ QaQ Qbp QqM Qai QJ Qaa QaR QN QG.
Import Qa05.
Import QaDT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem Yk58 input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
selfbalance_ready s bs tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Ready
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live) ((Res & Pack) & Clear & Capacity).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
destruct(Yg3V input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak ws item kb
D Root Site U P Time Floor Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work Placed Prefix)as(Pt & Ct).
destruct(Yg3U input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D Root Site U P Time Floor Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Buf Fetch Call)as(((Xt & _) & _) & _).
pose proof(proj1(proj1 Xt))as(Et & _).
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
YeG s t bs tx msg fence first /\memory t x=memory s x).
{ intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(YxU s ev rec hp x(Yev s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(Yk57 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak x
D Root Site U P Time Floor Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call
(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(Y6a s t ev rec Fr Full(fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:YeG s t bs tx msg fence first).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj1(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
split;[split|split].
4:{ exact(YaML s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns /\owns data(8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items & Rows & Apart).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact(Ye54 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo items
D Root Site U P Time Floor Order Before After N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Rows Fetch Call).
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End QdBw.

Module QdBx.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh QcH Qqx Qbib QaDB Qf3 Q1H QiF QaUz Qart Qvg QbwX QbS8 Qas QL4 QY QT QR6 Qan QatP QoU QaK QZ Qf7 QaE QaD Qpb QQ QaQ QbS Qbp QqM Qai QJ Qaa QaR QN QG QaO Qeu.
Import Qa05.
Import QaDT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem YlDH input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Fields Key Kpl PL Layout((Res & Pack) & Clear & Capacity).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(YaJ _ _ _ N)as((_ & Gap & _) & _).
assert(FloorT:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items & Rows & Apart).
destruct(Yd21 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first(n2w 0)address lo items
D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))FloorT Rows Fetch Call)as(RowsT & _ & _ & _ & Et & _).
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->
(exists w q,YaA s w q /\YaA t w q) /\YeG s t bs tx msg fence first /\memory t x=memory s x).
{ intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(YxU s ev rec hp x(Yev s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(Yd22 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(Y6a s t ev rec Fr Full(fun x A H=>proj2(proj2(Keep x A H))))as Stable.
assert(Shared:(exists w q,YaA s w q /\YaA t w q) /\YeG s t bs tx msg fence first).
{ destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(O:YdW s ev(ev+n2w 88)%w).
2:{ destruct(Keep _ O ltac:(rewrite Off by lia;lia))as(W & Reg & _);auto. }
- left;exists tab;split;[exact Name|now left].
}
destruct Shared as((ws & item & Prefix & Ct) & Transfer).
split;[split|split].
4:{ exact(YaML s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns /\owns data(8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
- destruct C as(owns & Rt & O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & Low & High & Eq)].
+ destruct C as(other & Ro & O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact RowsT.
+ intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w & q & b & len & c & z & Cache & Alloc & Seg & Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew & Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj Prefix(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End QdBx.

Module QdBy.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import BBCopy Qig QcH Qakg Qqx Qbib Qavd QbJZ QaKF QaBF QiF QvN Qvg Qas QT Qah QcK QaK QaD QdL QQ QaQ Qbp Qab Qai QJ Qaa QN QG Qad.
Import QbX6 QaJS QblD Q1H Qf3 QblB QaUz QatP Qb9 QaE Qbpy QmP QuW QY QzN QeJ.
Import QaMW Qa05.
Import QaDT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem Yjxx start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros main builder M Base U P Root Path At Time AtHead Range Fetch Call After Head Layout.
assert(Ready:YaIi s bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(YaIi s bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(YcGN s bs pl rows n bo arr tx log buf address msg fence first lo(proj1 Head)(proj1(proj2 Head))).
refine(YcWR start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(YdVE s bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
destruct Head as((Res & Pack) & Clear & Capacity).
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))
as(R & ReadyR & Safe).
destruct(Ygk0 s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm
X After Prefix Lay Gap0 Live Ready)as(L & Gap & Rows & Storage).
destruct(Yub s ev Buf Arena(Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(Y3N start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
pose proof(YQp s t _ Ms Fetch(YbJu op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Lay as(H & _ & Max & BT & TF & FM & MF & FH & _).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0 & b & len & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
pose proof X as(_ & _ & _ & Slot).
pose proof(Yfm8 start s t root stack ev rec tail l op _ _ bs tx msg fence first hp C H Max(Res ev E)
M Site Range Fetch Ms N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Origin.
pose proof(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte LK)as Post.
pose proof(YXT s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte LK)as Saved.
assert(Unique:forall e,YD t e ->e=ev).
{ intros e A;assert(B:YD t ev)by exact(proj1(proj1(proj1(proj1 Origin))));unfold YD in A,B;rewrite B in A;now injection A. }
assert(Big:Yj s l 16<>panSem.Word(n2w 1)).
{ destruct Storage as(d & n0 & c & _ & _ & (Data & _) & _).
exact(Capacity ev E l d Slot Data). }
split.
- split.
+ intros e A;rewrite(Unique e A).
exact(YkJK s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm ev rec l
Lay Post Saved Slot(Res ev E)Origin Big).
+ intros e A;rewrite(Unique e A).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L R Rows ReadyR)
as(Q & Common & Sub).
apply(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Q).
* apply(Ybue s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm Q
Common Lay After Dom Byte J).
refine(conj St(conj Bs(conj Ts(conj _(proj2(proj2(proj2(proj2 Foot)))))))).
intros a Hit;apply Keep;left.
destruct Hit as[[B|[T|[Msg|(r & b & len & I & Seg & Cell)]]]|D];[left;now left|left;right;now left|left;right;right;now left| |now right].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj1(Sub r I))|now right].
* intros r I;refine(Yjxu s t ev rec l hp r Slot Origin _(Safe r(proj2(Sub r I)))).
destruct Common as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
intros c k;exact(YOw s hp r c k(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))).
- split.
2:{ intros e A v d S D Tiny;rewrite(Unique e A)in S.
destruct Origin as((_ & _ & _ & Name) & _ & stop & _ & O).
rewrite Name in S;injection S as <-.
destruct(O d 1 D Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))
as[(_ & Old)|(_ & _ & Size & _)];[contradiction|lia]. }
intros e A;rewrite(Unique e A).
assert(Ct:YaA t ws item).
{ pose proof Cache as(h & H0 & _ & _ & Low & C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yh4 s t hp top ws item C0(proj1 Span)_ Dom Byte _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
- intros base len a W Fit;apply Keep;right;right;exists base,len;auto. }
intros(w & q & b & len & c & k & Cq & Alloc & Seg & Low & Above & Bad).
destruct(live_cache_unique t ws item w q Ct Cq)as(-> & ->).
destruct(YeGU s t ev rec l hp Slot Origin b len Alloc)as[Prev|Fresh].
+ apply(Clear ev E);exists ws,item,b,len,c,k;auto 8.
+ destruct Cache as(h & H0 & _ & _ & Ws & C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as <-.
destruct(Ykw s hp ws item Ws C0 c k(or_intror Seg))as(_ & _ & End).
apply Bad;right;lia.
Qed.
End QdBy.

Module QdBz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 BBCopy Qkh QbKm Qqx Qbib Qa05 QaDB Q1H QiF QaUz Qart Qtj QCm QblB Qto QbGJ Qci4 Qbt9 QbXV Q8u Qvg Qas QT QR6 Qan QuV QatP QoU QaK QaE QaD Qhk Qpb QyH QQ QaQ QqM Qai QJ Qaa QaR QN QG Qaz QdZ.
Import QaDT.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem Yld9 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->YKG start pl ->eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
YbQY s bs tx pl ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target((Res & Pack) & Clear & Capacity)Layout.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(Yub s ev Buf Arena(Ready ev E))as(H32 & _ & _ & Al & _).
destruct(Target ev E)as(cm & target & PC & Fit & Ptr & Cell & Where).
assert(K:YdQ s bs tx target).
{ destruct Where as[LowT|Known];[exact(YaIo s bs pl rows n bo arr tx log _ msg fence first target(proj1 Ix)LowT)|exact Known]. }
pose proof(proj2(YfL s bs tx target(proj2(proj2(proj1 Ix)))K))as Account.
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0 & Live0 & Safe).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:Ygj bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Yg73 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys(Yn _ _ _ _ _ _ Path At)Time U P Sponge Nib(or_introl Early)PL KeyGap After O BA Low
Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key ltac:(right;split;[exact Fit|right;lia])Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call)as KeptRegions.
assert(Transfer:YeG s t bs tx msg fence first).
{ intros X0 R0;exists X0;split;[exact(KeptRegions X0 R0)|auto]. }
destruct(Yg77 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys(Yn _ _ _ _ _ _ Path At) (ex_intro _ driver Path)Time U P Sponge Nib Early PL KeyGap After O BA Low
Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key Fit ltac:(right;lia)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(RowsT & Pt & next & Ct & GapT & LocT & Carry).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
destruct(YaWd input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Time U P CacheHead Fetch Call)
as((((Et & _) & _) & _) & _).
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(Ybf5 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Site Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(Y6a s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(YaML s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns /\owns data(8*cap)).
{ destruct Old as[Del|(q & c & S & D0 & Z & SmallC & High & Eq)].
- destruct C as(owns & Rt & DelOwned);exists owns;exact(conj Rt(proj1(DelOwned ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z SmallC High)). }
destruct Owned as(owns & Rt & Own).
destruct(Transfer owns Rt)as(more & T & Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q & c & S & D0 & Z & SmallC & High & Eq)].
+ destruct C as(other & Ro & DelOwned);exact(proj2(DelOwned ev rec(or_introl eq_refl)_ _ Del)).
+ exact(proj1(Res ev E q data c S D0 Z SmallC High)).
- intros e Ae;rewrite(Id e Ae).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+ exact RowsT.
+ intros r I region len c z Alloc Seg;exact(Safe r(proj2(Both r I))region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae).
exact(YbDs s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E)
(proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End QdBz.

Module QdBA.
Import Qcs Qdj QaQ5.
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
Import QJf QjB Qh0 Qciv QvN Qtj Qb9 Qpa Q8L Qatz QaBW QbS4 Qa4k QaYO QCE Q8u Qct7 Qiw Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Q0P Qab Qai Qao QJ Qcn QeR Qac Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YlhM input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
(w2n target+20<=w2n bs \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
YbS x bs tx ->Yb1 x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YLI h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ya2j input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(Yalu head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b Yof read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(Ya9V h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YKU u target read_args op ol ort(YcV _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(YgX h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Yb47 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(YhW u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & _).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(YdJq z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(YdD x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YaAz x target args p ls rt(YcV _ _ _ _(proj1 M)At)Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
apply(YeA x c t bs tx msg fence first(Ya1 x c bs tx msg fence first eq_refl)).
exact(Yewi input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low
(YhW z c bs target Close Kz)
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End QdBA.

Module QdBB.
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
Import QJf QjB Qc0F Qtj Qb9 Qpa Qa4k QaYO QCE Q8u Qiw Qas QY QT Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Q0P Qab Qai Qao QJ Qcn Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem YlhZ input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->
QJ.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb1 x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Yalu head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(Ya9V h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
apply(YeA x c t bs tx msg fence first(Ya1 x c bs tx msg fence first eq_refl)).
exact(Ygwb input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(YhW x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.
End QdBB.

Module QdBC.
Import Qar QaLN.
Import Qcs Qdj.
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
Import Qbid QayB QJf QjB QaLP Qbgf Qh0 QPb QvN Qtj Qb9 Qpa QcZi QcHQ Qbez Q8L Qatz QdBA QaBW QaBX QaFS QaCn QbS4 QdBB Qb3r Qa4k QaBG Qciy QCE Q8u QbJU QbzI QcZl Qiw QatJ Qas QY QT QsA Qce Qt5 Qan Qp7 Qap Qij QaD QaV QBT QdN QQ Qa6 Qsk Qab Qai QJ Qcn QeR Qac Qaa QmP QaR QN Qar Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem Ylh6 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybs s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yat(YH5 pl)cache ->
w2n target+20<=w2n bs ->w2n log+YH<=w2n bo ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
G h ->R h items ->
YbS h bs tx ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
YZ h bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
G t /\YZ t bs tx msg fence first X /\exists L,R t L /\(forall q,List.In q L ->Yat X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Target LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
assert(Position:w2n target+20<=w2n bs \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64))by now left.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg /\Yul h ws bs beg last).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & Hp & _ & Limit & BT & TF & FM & MF & FH & Bs & _).
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & W & _).
destruct Ph as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(YbeU h h ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(RO:=fun u:state 64 HostMemory.HostMemory=>YZ u bs tx msg fence first X).
set(Inv:=fun u=>G u /\RO u /\exists L,R u L /\(forall q,List.In q L ->Yat X q)).
refine(Yapj h t ev Inv r lower M Ev Fr _ _(conj Gh(conj RH(ex_intro _ items(conj Rh Away0))))Run Good Time).
- intros x y Mx Op(Gx & RX & L & Rx & Ax).
split;[exact(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(Yx7 x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)Ax)].
destruct Op as(Gl & Dm & B & W).
refine(Yiz x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx & RX & L & Rx & Ax)En Body Bound.
assert(Keep:(G z /\ R z items) /\(YbS x bs tx ->YbS z bs tx) ->Yb1 x z bs tx msg fence first ->Inv z)
by(intros((A & B) & _)Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[YTW List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
destruct(YIG h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(YJG x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yuj ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+ destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDE At))Ev)as Ex.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(Ya95 head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcK x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(Yblv head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior(n2w 0)address lo L v ltac:(lia)Mx Fr Ex(All site x At) (Yh5 x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcK x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body X(Ya1 x e bs tx msg fence first eq_refl X RX)).
+ apply Keep.
* exact(Ya2j input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
* exact(YlhZ input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound).
+ assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache Yof u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(Ya2j input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)Iu). }
apply Keep.
2:{ exact(YlhM input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(YbUn input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia)Forest Gh Rh At Here En Body Bound)as(Post & CurIx & _);exact(conj Post CurIx).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ydap h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Top Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(Yhsi input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcK x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(Yg45 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YCn y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)
PL Before After LB BA LF Sponge Nib OriginHead(YdD x y bs tx eq_refl Ix)Target Addr KeyArg Work
(YnS x y ws bs eq_refl P0) (YcD x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & _).
destruct(Yk8H input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(YCn y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)
PL Before After LB BA LF Sponge Nib OriginHead(YdD x y bs tx eq_refl Ix)Target Addr KeyArg
(Ya1 x y bs tx msg fence first eq_refl X RX)Away0 Kpl Older Above Packet Body Bound)as(RZ & next & Wz & SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(YCn z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End QdBC.

Module QdBD.
Import QaQ5 Qlj.
Import Qcs Qdj.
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
Import QJf QjB Qbgf Qh0 Qcab QEj QaAn QvN QaSB Qtj QCm Qb9 Qpa QaGY QcGG Q8L Qcad QdBC QcY9 Qb3r Qa4k QaBG QaOG QaKG QaYO QaRR Qciy QCE Q8u QcGL QaC7 Qiw QatJ Qas QY QT Qah QR6 Qfq QQH QaDp QaBA Qan Qp7 QaK Qap QuH QaD QacC QdN QQ Qv3 Q0P Qab Qai Qcf Qaf Qc1 QJ QaW Qcn QeR Qac Qag Qaa Q6C QaR QN Qar Qa3 QdO QG Qaz Qby Qad QdZ Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Ylh5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target X items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->YKG start pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YbS s bs tx ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
w2n target+20<=w2n bs ->Yba start ws ->w2n pl+64<=w2n ws ->Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yat X q) ->
Ya0 t ev rec /\YZ t bs tx msg fence first X /\
exists L,Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
(forall q,List.In q L ->Yat X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
pose proof(YjS input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YzO pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg /\Yul s ws bs beg last).
{ pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & W & _).
destruct Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(YbeU s s ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg & last & Lbeg & Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>YZ t bs tx msg fence first X /\(forall q,List.In q items ->Yat X q)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Ylu ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\Q L t) /\Ya0 t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX & AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(YcB8 Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Path Fetch Ms Fr Gap(Ycz s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Fh:Yul h ws bs beg last).
{ change(Yul(Yl h)ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(YarY h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdD s h bs tx Eq Reads)Position))as BK.
destruct(Ylh6 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BK Ch Sep OriginHead InputGap Position O LowFloor Older Above Packet PW
(YnS s h ws bs Eq Placed)Loc Gh Rh(YdD s h bs tx Eq Reads)Eval Good End
(Ya1 s h bs tx msg fence first Eq X RX)Away0)
as(Gy & RY & L0 & Ry & Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top & _ & _ & _ & H & A & Lim & _).
refine(YsX y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }

assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yy)with scratchStart in Top;lia).
refine(Yg9E h y ev rec r lower kb bs Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px En Call Bound.
- destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
exact(Ya0p x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call).
- destruct(Yalu head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(Ya9V h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 Mh)At)T Here En)as(-> & Addr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(proj2(YarY h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdD s h bs tx Eq Reads)Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in *.
exact(Yb48 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(YpM x c ev rec eq_refl Px)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- pose proof(proj2(YarY h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdD s h bs tx Eq Reads)Position))as BlockKey.
destruct(YbUn input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap
(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh At Here En Call Bound)
as(_ & _ & Stay).
exact(Stay rec Base Bs0 Px).
- pose proof(proj2(YarY h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdD s h bs tx Eq Reads)Position))as BlockKey.
destruct(Yect input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap
(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh
(YdD s h bs tx Eq Reads)Eval End At Here)as(Gx & Rx & Ix).
destruct(Ydap h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcK x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(YarY c bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) (YdD x c bs tx eq_refl Ix)Position)as(Phase & Block).
destruct(Yg9x input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCn c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(YahU head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
apply(YpM fin z ev rec(eq_trans Exit Finish)).
exact(Ye5T en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia)A K T
(WidthLookup(WidthQuery(YaLf x args ls rt(YcV _ _ _ _(proj1 Mh)At)En)))Fr
(YpM mid en ev rec Frame(KeepQuery ev rec Fr(YpM x c ev rec eq_refl Px)))Update).
Qed.
End QdBD.

Module QdBE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaA QaB QctF QcG3 QaSB QbS2 Qa9F QbaY QaOG QaC7 QeH Qas Qah QU QJB QLb Qp7 Qap Qba QaD QQ Qcf QbN QaG QN Qar QCw QBY Qad Qcd.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.




Import panProps.
Import Parameters.
Theorem Yk5I {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
mapped s ->Ybs s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
YEU s tx prior log kb address lo items hp outer registry count ->
w2n log+YH<=w2n tx ->w2n target<=w2n log ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
YDZ s ->
evaluate(Yqn,s)=(Some(panSem.Return ret),t) ->forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice)After Low Addr K Table Four Run watch High.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold Yo in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log YH)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(Room:w2n log+YH<=w2n hp)by lia.
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(Yaa0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
pose proof(YahZ s tx hp log kb outer registry target Live Low)as Q.
set(rest:=YQX outer active).
assert(Group:YcS s hp owns(outer::(items++rest))).
{ apply(Ywe s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(Yrl _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yv outer<>Yv q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(Yrl _ _ _)I0)))]. }
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yo3,s)=(None,u))in Sel.
destruct(YbLf s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,Y3l k ->keeps_key k Ydm Yo3=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_ & Closed)Checked;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
rewrite <-(Yfa7 s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YcE0 u t h log src kb ret(YP _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)
_
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr & Earlier & Far & _).
destruct(YaB YzI _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold YzI in Sel;rewrite evaluate_eqn in Sel;cbn[YCp evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcU _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yv r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(Yv r))s)in *.
assert(T:Ya u(strlit "inner")(Yv r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
refine(YcE0 u t hp log r kb ret M H Fit(YhL s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End QdBE.

Module QdBF.
Import Qcs Qdj QaQ5.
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
Import QJf QjB QcZW Qh0 Qciv QvN Qtj Qpa Q8L Qatz QaBW QbS4 Qa4k QaYO QCE Q8u Qiw Qas QY QT QU Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Q0P Qab Qai Qao QJ Qcn QeR Qac QNg Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).

Theorem YlhN input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n ws ->Yb7 h ws bs ->YjX pl bs msg cache ->
(w2n target+20<=w2n bs \/ (w2n Yy<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
YbS x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yll sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YLI h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
pose proof(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ya2j input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(Yalu head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b Yof read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(Ya9V h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YKU u target read_args op ol ort(YcV _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(YgX h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Yb47 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(YhW u e bs target eq_refl(Keys target Key))
(YcD u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcK u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & _).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(YdJq z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(YdD x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YaAz x target args p ls rt(YcV _ _ _ _(proj1 M)At)Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
exact(YfLK input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(Yn _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low
(YcD z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(YhW z c bs target Close Kz)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcK z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End QdBF.

Module QbeS.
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
Import QTS QaGY QCE QT QU Qp7 QaK Qap QaD QaV QQ Qbp QaH Qcf QJ Qac Qag QiU QN QEZ Qay.
Import Qar.
Import QeO Qel QhE QhH.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Lemma sstore_route:exists n,YfR(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma Yg9F {F} main(start a out:state 64 F)ev rec watch:
reached main start Yz a ->
eval a Yan=Some(ValWord(n2w 85)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->Yen ev rec watch ->
(forall h y r,reached main start(Yh guestFn_op_sstore)h ->
Yl h=Yl a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
Ya0 y ev rec /\memory y watch=memory h watch) ->
evaluate(Yz,a)=(None,out) ->memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=YaY a(n2w 85)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yl y=Yl x ->
Ya0 x ev rec /\memory x watch=memory a watch ->
Ya0 y ev rec /\memory y watch=memory a watch).
{ intros x y SF(St & Mem);split;[exact(YhF x y ev rec(f_equal(@Yx _)SF)St)|].
now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->
Ya0 z ev rec /\memory z watch=memory a watch).
2:{ destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(proj2(Transfer z _ Run Logic.I)).
- destruct(Transfer z _ Run eq_refl)as((Ev & Cur & Empty & _) & Az).
pose proof(YP _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Act)as(_ & Keep2).
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End QbeS.

Module QdBG.
Import QaQ5.
Import Qcs Qdj.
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
Import Qbid QJf QjB Qbgf Qh0 QciJ Qcab QEj QaAn QvN QaSB Qcal Qtj QCm Qpa QcGG QdBE Q8L Qatz QaBW QdBF QaH3 QbS4 Qb3r Qa4k QaBG QaOG QaYO QaRR QbeS QbTb Qciy QCE Q8u QaDt QcGL QaC7 Qiw QatJ Qas QY QT Qah QR6 Qel FirstDirectRows QQH Qt5 QaDp QaBA Qan Qp7 QaK Qap QuH Qij QaD QacC QdN QQ Q0P Qab Qai Qaf Qc1 QJ QaW Qcn QeR Qac Qag Qaa Q6C QN Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->YKG start pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YbS s bs tx ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
w2n target+20<=w2n bs ->Yba start ws ->w2n pl+64<=w2n ws ->Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YJz ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Yen ev rec watch ->
memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead(phead & AtHead)Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(KeyHead:FLOOKUP(globals head)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YzO pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg /\Yul s ws bs beg last).
{ pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & W & _).
destruct Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(YbeU s s ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg & last & Lbeg & Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(Yg9F main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Fh:Yul h ws bs beg last).
{ change(Yul(Yl h)ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(YarY h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdD s h bs tx Eq Reads)Position))as BK.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(Ycby h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YabD head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(Ya0p x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(Yalu head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(Ya9V h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 Mh)At)T Here En)as(-> & Addr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(proj2(YarY h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdD s h bs tx Eq Reads)Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(Yb48 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(YpM x c ev rec eq_refl Px)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+ exact(YcZ9 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Sx High BelowSp
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- pose proof(proj2(YarY h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdD s h bs tx Eq Reads)Position))as BlockKey.
destruct(YbUn input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap
(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh At Here En Call Bound)
as(_ & _ & Stay).
split;[exact(Stay rec Base Bs0 Px)|].
assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Yof u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdD s h bs tx Eq Reads)Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(Ya2j input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YlhN input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead PW(YnS s h ws bs Eq Placed)
Loc(or_introl Position)Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp).
- pose proof(proj2(YarY h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdD s h bs tx Eq Reads)Position))as BlockKey.
destruct(Yect input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap
(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh
(YdD s h bs tx Eq Reads)Eval End At Here)as(Gx & Rx & Ix).
destruct(Ydap h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcK x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(YarY c bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) (YdD x c bs tx eq_refl Ix)Position)as(Phase & Block).
destruct(Ydao input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCn c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(YahU head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
split.
2:{ rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin).
rewrite(Yk5I en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v Me Re Selected After ltac:(lia)A K T
(WidthLookup(WidthQuery(YaLf x args ls rt(YcV _ _ _ _(proj1 Mh)At)En)))Update watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High). }
apply(YpM fin z ev rec(eq_trans Exit Finish)).
exact(Ye5T en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia)A K T
(WidthLookup(WidthQuery(YaLf x args ls rt(YcV _ _ _ _(proj1 Mh)At)En)))Fr
(YpM mid en ev rec Frame(KeepQuery ev rec Fr(YpM x c ev rec eq_refl Px)))Update).
Qed.
End QdBG.

Module QdBH.
Import Qlj.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbKm Qqx Qbib Qa05 QaDB Q1H QiF QaUz Qart Qtj QCm QbGT QblB QdBD QdBG Qb3s QcGM Q8u Qvg Qas QL4 QT QR6 Qan QuV QatP QoU QaK QZ Qf7 QaE QaD Qpb QQ QaQ QqM Qai QJ QeR Qaa QN QG Qaz QdZ.
Import QaDT.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem YlhW input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->YKG start pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->YbS s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YbJR s bs pl ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfj t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Reads Older Above Packet Target Layout((Res & Pack) & Clear & Capacity).
pose proof(YjS input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(Yub s ev Buf Arena(Ready ev E))as(H32 & _ & _ & Al & _).
destruct(Target ev E)as(cm & target & PC & Fit & Ptr & Cell & Where).
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0 & Live0 & Safe).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:Ygj bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(YaQ8 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ylh5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s ev)items ws cache
D M Base Sys(Yn _ _ _ _ _ _ Path At)Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I))))
as((Et & _) & RT & advanced & RowsT & Apart).
assert(Id:forall e,YD t e ->e=ev).
{ intros e Ae;unfold YD in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(YDs s root stack ev rec tail l hp N X Hp Limit watch Owned High)
as(_ & Hand & _ & Level & _).
refine(sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys(Yn _ _ _ _ _ _ Path At)Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YxU s ev rec hp _(Yev s ev rec Full)Fr Hp Owned)as[H|[H|[H|H]]];
try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(Y6a s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(YaML s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcJ t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(YdhN s bs tx msg fence first ev rec tail hp Hp C(Res ev E)_ _ Old))|].
exists(YcJ s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(Y1F t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae);destruct(Yg9z input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial
D M Base Sys(Yn _ _ _ _ _ _ Path At)Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call)
as(_ & _ & _ & next & Ct & _ & _ & Carry).
exact(YbDs s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E)
(proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End QdBH.

Module QcJ9.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqx QdBs QdBt QdBw Qj2 QbwR Qbii Q1H QiF Qvg Qas QT Qau Qan Qaj Qc6 QaD Qpb QQ QaQ Qcy Qbp Qab Qai Qor QJ Qaa QN QG Qaz.
Import QdBx Qeu QR6 QaK QbE.
Import QdBy.
Import QdBz QKZ QbS7 Qpa Qtj QCm QdZ QY.
Import Qb3s QdBH QeR.
Import QaDT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).



Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).


Definition Yb2X(head a:S)(b:word 8):Prop:=
YarW a b /\
(~(w2n b=49 \/w2n b=63 \/w2n b=59)) /\ w2n b<>60 /\ w2n b<>93 /\ (w2n b=71 -> Yban head a msg /\ ~selfbalance_ready a bs tx) /\
(w2n b=84 -> Yban head a msg /\ ~YbQY a bs tx pl) /\
(w2n b=85 -> Yban head a msg /\ ~YbJR a bs pl) /\
~(160<=w2n b<=164).

Lemma Ygk2 input ctxt s0 k sys head lower bound cut kb cell dir floor packet stop dst:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->lower<=bound ->bound<cut ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo bound ->
Yq7 head bound ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p x,reached driver head p x ->FLOOKUP(globals x)Yd2=Some(ValWord kb)) ->
w2n YF<=w2n pl ->Ya9 start pl ->YKG start pl ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->w2n msg+40<=scratchStart ->
(forall x,QbE.driver_prefix head x ->cut<clock x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x) ->
YaIk bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)YarW ->
YaIk bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb) (Yb2X head).
Proof.
intros D start main U P Root Path Time Floor Key Before After BoundLe Lt Past Credit Kpl PL Stable SP Nib Early O BA Low Older Above Packet To DstEnd Fit Prior Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Path)as At.
refine(YcWP bs pl rows n bo arr tx log buf address msg fence first lo start head bound cut kb
YarW(Yb2X head)M At Before After Lt(fun x Pr On L=>proj1(Past x Pr On L))_ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|].
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Past x Pr On ltac:(lia))as(_ & _ & Joint).
pose proof(Ycf head x Pr)as Loop.
destruct(YeF x On)as(w & G & Pos & Eq).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Eq))as Iter.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Iter))as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Dispatch.
assert(AtHead:Yut start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists bound,x;refine(conj BoundLe(conj Pr(conj On(conj _(conj eq_refl(conj Past Credit))))));lia. }
pose proof(Prior x Pr ltac:(lia))as Gx.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
split;[|split;[|split;[|split;[|split;[|split]]]]];intro Kind.
- apply Bad;refine(YhuL input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb(w2n b)
D M(Yad guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)
Key Kind LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YiG7 input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)
Key LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YlDH input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)
(proj2(proj1(proj2 Gx))) (Stable _ _ Dispatch)Kpl PL LayoutEn Hen).
- assert(No:~selfbalance_ready(dec_clock x)bs tx).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
exact(YgYE head(dec_clock x)bs msg dst To DstEnd Fit tx(YcEA head(dec_clock x)msg Same)). }
intro Ready;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(Yk58 input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)
Ready LayoutEn Hen).
- assert(No:~YbQY(dec_clock x)bs tx pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(YcEA head(dec_clock x)msg Same)as(Link & Eq32).
pose proof(proj1(proj1 Gx))as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|now left]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(Yld9 input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M(Yad guestAst _ s0 D)U P Root Path Dispatch Time AtHead
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)
SP Nib PL Before After ltac:(lia)BA ltac:(lia)Key Early Fetch Call Ge(Stable _ _ Dispatch)ltac:(lia)_ Hen LayoutEn).
intros child Active.
destruct(Target child Active)as(cm & target & LowCm & TopCm & C1 & C2 & Where).
exists cm,target;refine(conj LowCm(conj TopCm(conj C1(conj C2 _)))).
destruct Where as[Small|Known];[now left|right].
exact(YCQ(dec_clock x)en bs tx target Known eq_refl eq_refl eq_refl).
- assert(No:~YbJR(dec_clock x)bs pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(YcEA head(dec_clock x)msg Same)as(Link & Eq32).
pose proof(proj1(proj1 Gx))as(hp & _ & _ & _ & _ & _ & _ & BT & TF & FM & _).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|exact DstEnd]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
exact(YlhW input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M(Yad guestAst _ s0 D)U P Root Path Dispatch Time AtHead
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)
SP Nib PL Before After O BA Low Key Early Fetch Call Ge(Stable _ _ Dispatch)
(YdD(dec_clock x)en bs tx eq_refl(proj2(proj2(proj1(proj1 Joint)))))
Older Above Packet Target LayoutEn Hen).
- apply Bad.
refine(Yjxx start sys head en u lower(w2n b)bs pl rows n bo arr tx log buf address msg fence first lo kb
M(Yad guestAst _ s0 D)U P Root Path Dispatch Time AtHead Kind Fetch Call After Hen LayoutEn).
Qed.
End LogCases.
End QcJ9.

Module QcKa.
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
Import QaIM QblD Qf3 Q1H Qcts QaUz Qvg Q8y Qas QY QoU Qa1 QaE QbE Qcy Qac QN.
Import QatA.
Open Scope N_scope.
Local Opaque Yi evaluate.



Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).

Lemma Ylpz head(C:S->Prop)pre x:
layout_trace head C pre ->QbE.driver_prefix head x ->
clock pre<clock x -> C x.
Proof.
intros T P.
assert(Tail:clock pre<=clock x ->layout_path C x pre).
{ pose proof(Yhiv _ _ _ T)as Path.
induction P as[|u v Pr IH On Step];intro Bound;[exact Path|].
destruct(YeF u On)as(w & G & Pos & Eq).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock v<=clock u-1)in Le.
specialize(IH ltac:(lia)).
inversion IH;subst;[lia|].
match goal with H:evaluate(YU,dec_clock u)=(None,?y) |- _ =>
first[exact H | congruence]end. }
intro Lt;specialize(Tail ltac:(lia));inversion Tail;subst;[lia|assumption].
Qed.
End Trace.

Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).



End Head.
End QcKa.

Module Qc33.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import Qcjp QcJ9 Qho.
Open Scope N_scope.

 
Lemma YfXX bs pl rows n bo arr tx log buf address msg fence first lo head cut C G:
Ygk5 bs pl rows n bo arr tx log buf address msg fence first lo head cut C G
(Yb2X bs pl tx msg head) ->
YfDP bs pl rows n bo arr tx log buf address msg fence first lo head cut C G.
Proof.
intros(x & y & j & Trace & On & Iter & Next & Bound & Cx & Gx & Cy & Gy & Shape & Old & Lost & Work & Cases).
exists x,y,j;do 13(split;[assumption|]).
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & Filter & Ready & Rest)];[exact Done|].
exfalso.
destruct Filter as((_ & In) & Small & Copy & Transient & _ & _ & _ & Logs).
destruct Rest as(Destruct & Create & Store & Read & Self & (Delegate & Static) & Calls).
cbn[Yfi List.In]in In.
repeat destruct In as[Eq|In];try lia;contradiction.
Qed.
End Qc33.

Module QdBI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY Qel QoU QZ Qap Qf7 Qbp QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem YhXh {F}(x y:state 64 F)ev rec:
YG ev ->Ycp y ev rec ->
(forall p,Yen ev rec p ->memory y p=memory x p) ->
(forall b len,YcJ y ev b len ->YcJ x ev b len) /\
forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w cap) ->
Yj x ev 88=panSem.Word v /\Yj x v 0=panSem.Word d /\Yj x v 16=panSem.Word(n2w cap).
Proof.
intros(_ & Roof & _) (tab & keys & nodes & ord & cap & size & stride & Init & _ &
(Lo & ON & NK & KT & TE) & (l & data & n0 & count & Read & _ & High & Gap & _) & Rec & Head & _)Keep.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall p, (w2n rec+104<=w2n p /\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/ w2n p=w2n ev+136) ->memory y p=memory x p).
{ intros p H;apply Keep;split;[|intro E;apply(f_equal w2n)in E;lia];
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia. }
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;rewrite Off by lia;lia).

assert(Log:forall v d c,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->
Yj y v 16=panSem.Word(n2w c) ->
Yj x ev 88=panSem.Word v /\Yj x v 0=panSem.Word d /\Yj x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as <-.
assert(Slot:Yj y ev 88=Yj x ev 88)by(apply Kp;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yj y l i=Yj x l i).
{ intros i I;apply Kp;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d & k & n & o & c & S0 & K & N & O & C & Rest)|(v & c & S0 & D & Size & More)].
- rewrite Init in S0;injection S0 as <-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite <-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A & B & C);right;exists v,c;auto 8.
Qed.
End QdBI.

Module QdBJ.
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

Import QcH QdBI Qakg QaIM Q1H QaUz QaGY QbM Qas Qh8 Qah QeO QfF QatP QbF Qap Qf7 QaE QaD QQ Qcf Qni QmP QN Qaq QhH Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YhXg(s t:state 64 F):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->(exists ev rec,YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
Ya0 t ev rec /\Ycp t ev rec) ->
evaluate(Ywz,s)=(None,t) ->Good s ->Good t.
Proof.
intros Before After Ms Stack Run Old.
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct Stack as(ev & rec & Fr & Lo & Gap & (Ev & Cur & (ew & Empty) & _) & Packet).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yae true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YD en ev)by(unfold YD;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite <-K by(right;now left);exact Cur).
assert(E:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
destruct(YsT en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys & Words).
assert(J:forall key,List.In key Qakg.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }

destruct(Ynl en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_ & Keep).
destruct(YhXh en u ev rec Fr Packet Keep)as(Alloc & Header).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(Yvi bs pl rows n bo arr tx log buf address msg fence first lo u(set_locals(locals s)u)eq_refl).
destruct(Yvi bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Old)
as((Logs & Active) & Clear & Capacity).
assert(Id:forall e,YD u e ->e=ev).
{ intros e Ae;change(YD u ev)in Ev;unfold YD in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1 & H2 & H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor & owns & R & Has).
split;[exact Floor|exists owns;split;[|exact Has]].
refine(Yiz en u bs tx msg fence first owns R D B0 Keys _).
intros;apply Words;lia.
- intros e Ae;rewrite(Id e Ae).
destruct(YJ1 en en ev bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L & Rows & Sep).
refine(Y1F u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+ refine(YaZC bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After en u Ymd _ Rows Body _ J _).
* intros key I;apply Keys;apply in_or_app;now left.
* intros;apply Words;lia.
+ intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws & item & b & len & c & k & (hp & H & Al & Max & Low & R) & Hit & Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _(conj(Alloc b len Hit)Rest)).
exists hp;split;[unfold Yo in H;rewrite Keys in H by(apply in_or_app;left;cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(Yh4 u en hp hp ws item R(N.le_refl _)_(eq_sym D) (eq_sym B0)_)))).
+ symmetry;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao(strlit "ws")allow _(Ymd,en)(proj1 Ms)_ _ _ Body);vm_compute;reflexivity.
+ intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(Ykw u hp ws item Low R b0 n0 Seg)as(_ & _ & End).
unfold YA in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1 & H2 & H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End QdBJ.

Module Qcvx.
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
Import QaA QalQ QasL Qr2 Qazo Qpx Qbro Qtj QaXU Q4v Qpa QTz Qbwn QdA Qas QY QiR QatP Qoc Qcc QaD Qpb QQ QqM Qkv Qac QeX QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Theorem Yeh3(pre x ep en:S)child rec parent prev kind message rest:
mapped x ->G x ->G en ->YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
Yl x=Yl pre ->clock x<=clock pre ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->
YbL start pre ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->
Yek bs tx msg fence first pre ->
evaluate(epilogue_call,x)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
Yl en=Yl ep ->
Yq9 pre en child rec parent prev kind message rest ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
pose proof(Yn3 x ep en High(Ymc ep en Same))as Hentry.
destruct(YmY bs tx msg fence first pre x X Ready)as(_ & _ & Fields & _).
pose proof(Ytk start pre x X Cut Buffer)as Bank.
destruct(YyZ start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
X Bank Sep)as(Head & _ & All).
pose proof(YbAz x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Ybh4 bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(YbHx x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct Target as((Act & Cur & Chain) & _ & _ & _ & Floor & Gap & Above & Fp & _).
assert(Ch:YaK x child rec((parent,prev)::rest)).
{ unfold YaK;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(Yim pre x _ _ _(f_equal memory X)Chain))). }
destruct(Fields rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Ch(or_introl eq_refl))))))as((_ & _ & Logx) & _).
pose proof(All child rec _ Ch parent prev(or_introl eq_refl))as Live.
pose proof(Yaba x ep en log Same Pass)as PassEnd.
destruct(Ye4p bs tx log msg fence first start x en child rec parent prev rest Head ReservedWords
PassEnd Seed Ch Fp ltac:(lia)
(fun b len Seg=>or_introl(packet_journal x parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)
msg fence first(w2n packet+96)b len Live(or_introl Seg))))as(Cx & Fullx & LowKeep).
assert(Reg:YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(Yc0X x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)
M ltac:(lia)Addr Low Reg Before After Epi Same PassEnd _ Live).
destruct Hentry as(Hi & _).
intros b len Alloc.
assert(K:forall a,YdW x parent a ->memory en a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(LowKeep a A L)|exact(Hi a H)]. }
destruct Alloc as[T|(l & cap & Slot & Data & Cap & Small & Heap & ->)].
- pose proof(Ya8f x en parent prev b len Fullx K T)as Old.
destruct Cx as(O & Rt & Seg);split;[now left|exists O;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Old)))].
- destruct Fullx as(tab & keys & nodes & ord & max & size & stride & Tab & _).
assert(P:Yj x parent 88=panSem.Word l).
{ rewrite <-Slot;unfold Yj;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yj en l i=Yj x l i).
{ intros i I;unfold Yj;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
split;[right;exists l,cap;auto 8|exact(proj2(Logx l b cap P Data Cap Small Heap))].
Qed.
End Entry.
End Qcvx.

Module QcKb.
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
Import QdBJ QaKh QbYn QaIM Qb99 Q1H Qtj Qb9 Qpa Qvg QY Qfq Qcz QcW Qa1 Qbj Qf7 Qcc Qc6 QaD QbE Qa5 QQ QbZ QbS Qab Qcf QJ Qac Qaa QN.
Import Q4v Qbgl QTz Qave.
Import Qcjq QaXU Qr2 QaN.
Import QcaW Qbro QatP QaA Qas.
Import Qa4s QcuZ Qce QaE.
Import QcH Qag.
Import QcaX Qada QbwU QGw Qbh.
Import Qcvx.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YzF bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcz.finish_body).

Definition YfYq cut:Prop:=
exists x y en z result,QbE.driver_prefix head x /\Yal Yap x=true /\
evaluate(YU,dec_clock x)=(None,y) /\Yal Yap y=true /\cut<=clock y /\
Layout y /\G y /\Boundary y /\~Good y /\
Layout x /\G x /\Good(dec_clock x) /\Boundary x /\
reached YU(dec_clock x)body en /\mapped en /\G en /\Layout en /\
YjD x en /\Yb1 x en bs tx msg fence first /\
evaluate(body,en)=(Some result,z) /\cut<=clock z /\~Good z /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\
(forall rv,result=panSem.Return rv ->Yl y=Yl z) /\
(forall e r,YD z e ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) ->return_view z e r) /\
(exists ws item,YaA x ws item /\YaA en ws item) /\
exists child rec parent prev kind message rest,
YaK x child rec((parent,prev)::rest) /\Yiq x rec parent prev kind message /\
kind<>n2w 0 /\w2n child+280<=w2n prev /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\
Yj en rec 16=panSem.Word kind /\
YBl bs pl rows n bo arr tx log buf msg fence first en /\
Yfe x en tx msg /\Yq9 x en child rec parent prev kind message rest /\
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo /\
(kind<>n2w 2 ->Y7i bs pl rows n bo arr tx log buf msg fence first en) /\
Ybic x bs tx msg fence first parent rec /\
Ycqc x child parent bs pl rows n bo arr tx log buf address msg fence first lo.

Theorem YfYm cut:
mapped head ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YfC8 bs pl rows n bo arr tx log buf address msg fence first lo start head cut Layout G ->
YfYq cut.
Proof.
intros M Fit Before After Low Addr(x & y & Trace & On & Iter & Next & Bound & Cx & Gx & Cy & Gy & Shape & Old & Bad &
Bx & By & Ready & mid & fin & ep & en & z & At & X & Done & End & Go & Y & Epi & Test & Arm & Eval & Same & Visit & Exit).
pose proof(path_mapped _ _ _ _ M(Ycf head x Trace))as Mx.
destruct(Ybpb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Arm Visit))as Hit.
assert(Fy:Yl y=Yl fin)by(rewrite Y;reflexivity).
assert(Out:exists result,evaluate(body,en)=(Some result,z) /\~Good z /\
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & Hz & Catch & U)].
- exists(panSem.Return rv);split;[exact Return|split;[|left;now exists rv]].
intro Ok;apply Bad;exact(Yvi bs pl rows n bo arr tx log buf address msg fence first lo z y(eq_trans Fy Frame)Ok).
- exists(Exception(strlit "EvmErr")exn);split;[exact Throw|split;[|right;now exists exn]].
intro Ok;apply Bad.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite Hz;exact(YP _ _ _ _ Throw Me)).
pose proof(eq_trans Fy U)as Yu.
apply(Yvi bs pl rows n bo arr tx log buf address msg fence first lo u y Yu).
refine(YhXg bs pl rows n bo arr tx log buf address msg fence first lo h u Before After Mh _ Catch
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo z h Hz Ok)).
destruct By as(((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & Inv) & _) & _) & _).
pose proof(proj1 Live)as St;pose proof St as(Ev & Cur & _).
destruct(Inv ev rec tail(conj Ev(conj Cur Spill)))as((l & _ & (Full & _) & _) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exists ev,rec;refine(conj Fr(conj(Ycz y ev rec Live)(conj Gap _))).
change(Ya0(Yl u)ev rec /\Ycp(Yl u)ev rec);rewrite <-Yu;exact(conj St Full). }
destruct Out as(result & Run & Lost & Flow).
assert(ReturnFrame:forall rv,result=panSem.Return rv ->Yl y=Yl z).
{ intros rv Eq;rewrite Eq in Run;destruct Exit as[(v & E & Fz)|(ex & E & _)].
- exact(eq_trans Fy Fz).
- rewrite Run in E;discriminate. }
pose proof(Ya4 _ _ _ _ _ _ _ _ Hit Iter Run)as Le.
exists x,y,en,z,result;do 20(split;[assumption|]);split;[lia|];refine(conj Lost(conj Flow(conj ReturnFrame _))).
split.
{ refine(YfwG start y z bs pl rows n bo arr tx log buf address msg fence first lo By _).
destruct Exit as[(rv & Return & Frame)|(exn & Throw & h & u & Hz & Catch & U)].
- left;exact(eq_trans Fy Frame).
- right;exists h,u;split;[|exact(conj Hz(conj Catch(eq_trans Fy U)))].
change(mapped(Yl h));rewrite Hz;exact(YP _ _ _ _ Throw Me). }
split;[exact Cache|].
destruct Rows as(child & rec & parent & prev & kind & message & rest & Chain & Link & Nk & Ahead & Cur & Tag & JointRows).
exists child,rec,parent,prev,kind,message,rest;do 6(split;[assumption|]).
assert(L:YgG bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(Yxi bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_ & Active) & _).
destruct(Active child(proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(YaH _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
split.
{ exact(YcLo start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en(path_mapped _(dec_clock x)_ _ Mx At)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same). }
split.
{ pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address lo mid ep
(path_mapped _(dec_clock x)_ _ Mx At)L Before After Low Addr Epi)as Restore.
exact(Ygn x mid en tx msg(Ygl x mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same))). }
assert(Selected:Yq9 x en child rec parent prev kind message rest).
{ destruct(YWR start x ep en Bank Test Same H)as(c & r & p & v & tag & m & tail & Target).
pose proof Target as((A & B & Sp) & (_ & _ & T0 & M0) & _).
pose proof Chain as(Ev & Rc & Sc).
rewrite Ev in A;injection A as <-;rewrite Rc in B;injection B as <-.
pose proof(Ylb x child rec _ Sc _ Sp)as Eq;injection Eq as <- <- <-.
destruct Link as(_ & _ & T1 & M1).
rewrite T1 in T0;injection T0 as <-;rewrite M1 in M0;injection M0 as <-;exact Target. }
split;[exact Selected|].
split.
{ exact(Yeh3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en child rec parent prev kind message rest(path_mapped _(dec_clock x)_ _ Mx At)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Selected). }
split.
{ intro Kind.
destruct(Ydng start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en(path_mapped _(dec_clock x)_ _ Mx At)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)
as[(Entry & Live)|(r & Rc & Two)].
{ exact Entry. }
rewrite Cur in Rc;injection Rc as <-;rewrite Tag in Two;exfalso;apply Kind;now injection Two. }
destruct Ready as(_ & _ & Saved & _).
split;[|exact JointRows].
apply(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))).
Qed.
End Cleanup.
End QcKb.

Module Qckz.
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
Import HostMemory.
Import asm.
Import extra.
Import Qpf QGw QeD Qb9 Qpa QTz QdA QY QZ QaE QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YcN3(before s:state 64 HostMemory.HostMemory)start bs tx msg fence first child rec parent prev message rest:
YbL start before ->YjD before s ->Yfe before s tx msg ->Yb1 before s bs tx msg fence first ->
Ycx bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
Ycx bs tx msg fence first s child /\Yj s child 112=panSem.Word message /\
YtW s child rec.
Proof.
intros Bank Protection Calls Pass Loc Msg Return.
pose proof Return as((Ev & Cur & _) & _ & _ & Fr & _).
destruct Bank as(e & r & tail & root & stack & ((A & C & _) & Ex & _) & _).
unfold YD in A;rewrite Ev in A;injection A as <-.
rewrite Cur in C;injection C as <-.
destruct Protection as(High & Keys & _).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo & Hi & _);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:Ycx bs tx msg fence first s child).
{ refine(YaQM bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
assert(ExS:YtW s child rec).
{ destruct Ex as(b & cap & top & B & K & T & H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto. }
exact(conj LocS(conj(eq_trans(WordKeep 112 ltac:(lia))Msg)ExS)).
Qed.
End Qckz.

Module Qb4g.
Import Qcs Qdj.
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
Import HostMemory.
Import asm.
Import extra.
Import Qpf QGw Qa4p Q2r Qr2 QcH3 Qtj Qada QeD Qb9 Qpa QabQ QTz Qa9K QaAp QdA QY QT QU Qcz Qow Qan QZ QaE QaD QQ QOg Qa6 Qai QJ Qac QbA QN QG QdZ Qae.
Import Qjq Qae7.
Import Qckz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YdpQ(head s z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:Prop:=
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
exists sn mid u last,reached finish_body s Yco sn /\Yl sn=Yl s /\
Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child /\Ya sn(strlit "msg")message /\
evaluate(Yco,sn)=(None,mid) /\
G mid /\mapped mid /\Yfe s mid tx msg /\Yqj s mid bs tx msg /\
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory s a) /\
(forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->
FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\
(Yj mid child 160<>panSem.Word(n2w 0) \/
(Yj mid child 160=panSem.Word(n2w 0) /\returned_deposit s sn mid child message /\Live mid /\YAu mid child rec bs tx msg /\
YDA s mid bs tx msg fence first)) /\
reached finish_body s YdO u /\
Ya u(strlit "child")child /\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message /\
Yl u=Yl(Ye2 mid parent prev) /\
evaluate(YdO,u)=(Some result,last) /\Yl last=Yl z /\
Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\
Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\
YHj s u parent prev bs tx msg fence first.

Theorem Yek9 input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
YbL start before ->YjD before s ->Yfe before s tx msg ->Yb1 before s bs tx msg fence first ->
Ycx bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(finish_body,s)=(Some result,z) ->
YdpQ head s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order
Bank Protection Calls Pass Loc Msg Parked Return M Gs Ls Fit Low Addr Flow Run.
destruct(classic(YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result))as[Normal|Failed].
2:{ destruct(YfXl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run)
as(en & mid & Site & Frame & Kind & Ch & Ms & Pre & _ & _ & Next).
destruct(Next Failed)as(Gm & (High & Keys) & Records & Flag & Pres & Replay & u & last & Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
exists en,mid,u,last;do 6(split;[assumption|]).
refine(conj Gm(conj(YP _ _ _ _ Pre Me)
(conj(Ygn s en mid tx msg(Ygl s en tx msg Frame)Records)
(conj(YyU s en mid bs tx msg(Yx8 s en bs tx msg Frame)Replay)
(conj _(conj _(conj(or_introl Flag)Rest))))))).
- intros q I Away;rewrite <- (f_equal memory Frame:memory en=memory s).
destruct Return as(_ & _ & _ & _ & Bottom & _);exact(High q ltac:(lia)Away).
- intros key I;rewrite(Keys key I),(f_equal globals Frame:globals en=globals s);reflexivity. }
destruct(YcN3 before s start bs tx msg fence first child rec parent prev message rest
Bank Protection Calls Pass Loc Msg Return)as(LocS & MatchS & ExS).
destruct(YgsQ input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS
MatchS ExS Parked Return Normal)
as(mid & u & last & (sn & Site & Frame & Kind & Ch & Ms & Pre & Ret) & Kept & Dom & Grow & Gm & Lm & Cm & Zero & Mm & Records & Replay & Upper & Globals & Rest).
exists sn,mid,u,last;do 6(split;[assumption|]).
exact(conj Gm(conj Mm(conj Records(conj Replay(conj Upper(conj Globals
(conj(or_intror(conj Zero(conj Ret(conj Lm(conj Cm Kept)))))Rest))))))).
Qed.
End Qb4g.

Module Qc34.
Import alignment.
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

Import QcH Qakg Q1H QbeO QaUz QCE Qa5v Qas QatP Qap Qf7 QaE QaD Qv3 QN Qaq QdO Qad Qbo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YgyJ(en u:state 64 F)ev rec:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->YD en ev ->YD u ev ->Ycp u ev rec ->
memaddrs u=memaddrs en ->be u=be en ->
(forall k,List.In k storage_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) ->
(forall p,w2n p+8<=scratchStart ->memory u p=memory en p) ->
(forall p,YNj ev rec p ->memory u p=memory en p) ->
Good en ->Good u.
Proof.
intros Before After Fr A Ev Packet D B0 Keep Words Band((Logs & Active) & Clear & Capacity).
destruct(Yc0P en u ev rec Fr Packet Band)as(Alloc & Header).
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)
by(intros k I;apply Keep;right;apply in_or_app;now right).
assert(Keys:forall k,List.In k Ylu ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)
by(intros k I;apply Keep;right;apply in_or_app;now left).

assert(HeapStep:forall hp,Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->table_heap_frame en u hp hp).
{ intros hp H Al Max;constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|
exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B0|].
intros;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
assert(Id:forall e,YD u e ->e=ev).
{ intros e Ae;change(YD u ev)in Ev;unfold YD in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1 & H2 & H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor & owns & R & Has).
split;[exact Floor|exists owns;split;[|exact Has]].

pose proof R as(hp & _ & _ & _ & H & Al & Max & _).
exact(YsX en u bs tx msg fence first owns hp hp R(HeapStep hp H Al Max)).
- intros e Ae;rewrite(Id e Ae).
destruct(YJ1 en en ev bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L & Rows & Sep).
refine(Y1F u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).

+ pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
exact(Yv0 en u hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows(HeapStep hp H Al Max)J Before After).
+ intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws & item & b & len & c & k & (hp & H & Al & Max & Low & R) & Hit & Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _(conj(Alloc b len Hit)Rest)).
exists hp;split;[unfold Yo in H;rewrite Keys in H by(cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(Yh4 u en hp hp ws item R(N.le_refl _)_(eq_sym D) (eq_sym B0)_)))).

+ symmetry;apply Keep;now left.
+ intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(Ykw u hp ws item Low R b0 n0 Seg)as(_ & _ & End).
unfold YA in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1 & H2 & H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qc34.

Module QdBK.
Import asm.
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

Import Q1H QbeO Qc34 Qa5v Qa2 QuS QZ Qap QbV Qf7 Qbw QaE QaD QQ QJ QN QQ9 QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YrJ)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.



Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yj1H(s t:state 64 F) (ev rec:word 64)r:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
YD t ev ->Ycp t ev rec ->evaluate(YiF,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Et Packet Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }

refine(YgyJ bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec Before After Fe Ev Et Packet Dom Be Keys _ _ Gi).
- intros;apply HK;lia.
- intros p H;apply HK;unfold YNj in H;lia.
Qed.
End CatchPacket.
End QdBK.

Module QcKc.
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
Import QaKh QdBK Q1H Qtj Qvg Qyl Qah Qce Qcz Qow QuS Qf7 QaE QaD QJ8 QQ QbS Qac QN QcE.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YzF bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcz.finish_body).

Lemma Ygl4 u last result parent prev:
mapped u ->YD u parent ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,u)=(Some result,last) ->~Good last ->
(forall rv,result=panSem.Return rv ->exists y,Boundary y /\Yl y=Yl last) ->
exists v o,evaluate(YiG,u)=(o,v) /\~Good v /\
((o=None /\evaluate(YiF,v)=(Some result,last) /\exists rv,result=panSem.Return rv) \/
(o=Some result /\v=last /\exists exn,result=Exception(strlit "EvmErr")exn)).
Proof.
intros M A Cur Before After Flow Run Bad Packet.
destruct(YaNS u last _(proj1 M)Run)as(Evr & Cvr).
change(evaluate(Seq YiG YiF,u)=(Some result,last))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YiG,u))as[[q|]v]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Prefix).
+ exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Prefix|split;[exact Bad|]].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- pose proof(YP _ _ _ _ Prefix M)as Mv.
destruct Flow as[(rv & ->)|(exn & ->)].
2:{ exfalso;exact(YlY YiF ltac:(unfold YlJ;cbn[List.In];tauto)v last exn(proj1 Mv)Run). }
destruct(Packet rv eq_refl)as(y & (((((e & r & tail & root & stack & Live & Nest & Spill & _) & Inv) & _) & _) & _) & Y).
pose proof(proj1 Live)as(Act & Rc & _);unfold YD in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as <-.
unfold YD in A;rewrite A in Act;injection Act as <-.
destruct(YaJ _ _ _ Nest)as((Fr & _) & _).
pose proof(proj1 Live)as(Ay & Cy & _).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l & _ & (Fy & _) & _) & _).
assert(Full:Ycp last parent prev)by(change(Ycp(Yl last)parent prev);rewrite <-Y;exact Fy).
assert(Ev:YD v parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,u)(proj1 M)dispatch_before_release_check None v Prefix);exact A. }
assert(Et:YD last parent)by(unfold YD;rewrite Evr;exact A).
exists v,None;split;[exact Prefix|split].
+ intro Ok;apply Bad;exact(Yj1H bs pl rows n bo arr tx log buf address msg fence first lo Before After v last parent prev _ Mv Fr Ev Et Full Run Ok).
+ left;split;[reflexivity|split;[exact Run|now exists rv]].
Qed.
End Cleanup.
End QcKc.

Module Qc35.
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
Import QcKc QaKh QbYB QaIM Q1H QbeO Qtj Qa5K Qa4s Qvg QY Qah QU QTm Qce Qcz Qow QuS QbV Qbw QaE QaD QJ8 QQ QbS Qqk QJ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YzF bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcz.finish_body).

Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

Definition YekN en s child parent prev:Prop:=
exists p x v o,Yl x=Yl s /\Ya x(strlit "child")child /\
((Yj s child 160<>panSem.Word(n2w 0) /\p=Yji) \/
(Yj s child 160=panSem.Word(n2w 0) /\p=Yyw)) /\
reached body en p x /\evaluate(p,x)=(o,v) /\
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\
~Good v /\return_view v parent prev.

Lemma YifD en s last result parent prev child empty:
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached body en YdO s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->~Good last ->
(forall rv,result=panSem.Return rv ->exists y,Boundary y /\Yl y=Yl last) ->
return_view last parent prev ->YekN en s child parent prev.
Proof.
intros M A Cur K Child Empty At Before After Result Dispatch Bad Packet View.
destruct(Ygl4 start bs pl rows n bo arr tx log buf msg fence first packet address
s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t & r & Run & Lost & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
destruct(YbES body en s t child empty r At K Child Empty Run Flow)as(p & v & C & CasesP & Site & Arm & Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj CasesP(conj Site(conj Arm(conj Flow(conj _ _))))))).
- intro Ok;apply Lost;exact(Yvi bs pl rows n bo arr tx log buf address msg fence first lo v t Frame Ok).
- refine(YbAS v last parent prev _ View).
intros q Obs;rewrite <-(f_equal(@memory 64 _)Frame:memory t=memory v).
destruct Cases as[(-> & Release & rv & Return)|(_ & -> & _)];[|reflexivity].
destruct(Packet rv Return)as(y & (((((e & rec & tail & root & stack & Live & Nest & _) & _) & _) & _) & _) & Y).
pose proof(proj1 Live)as(Act & _);unfold YD in Act,A.
destruct(YaNS s last _(proj1 M)Dispatch)as(Evr & _).
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr,A in Act;injection Act as <-.
destruct(YaJ _ _ _ Nest)as(((_ & Roof & _) & _) & _).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YP _ _ _ _ Run M)as Mt.
refine(YgH YiF t q(proj1 Mt)_(YiF,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Y8O as(Calls & Glob & Checked).
apply(YAI _ _ _ _ _ _(proj1 Mt)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Checked).
intros i[<-|[]]Eq.
unfold Yax5,YNj in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
Qed.
End Cleanup.
End Qc35.

Module QdBL.
Import asm.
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

Import Q1H QbeO Qc34 Qa5v Qa2 QuS QZ Qap QbV Qf7 Qbw QaE QaD QQ QJ QN QQ9 QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YrJ)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma Yj1c(x s t:state 64 F) (ev rec:word 64)r:
mapped x ->YG ev ->YD x ev ->YD s ev ->YD t ev ->
Ycp t ev rec ->w2n rec+104<=w2n ev ->Ywl x scratchStart(w2n rec) ->
evaluate(YrJ,x)=(None,s) ->evaluate(YiF,s)=(r,t) ->Good x ->Good t.
Proof.
intros Mx Fe Ex Ev Et Packet Gap Range Copy Run Gi.
pose proof(YP _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx & _ & Bx & _).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yao7 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }


refine(YgyJ bs pl rows n bo arr tx log buf address msg fence first lo x t ev rec Before After Fe Ex Et Packet
(eq_trans Dom Dx) (eq_trans Be Bx)_ _ _ Gi).
- intros k I;rewrite Keys by exact I.
exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;rewrite HK by lia;apply K;now left.
- intros p H;unfold YNj in H;rewrite HK by lia;apply K;right;lia.
Qed.
End CatchPacket.
End QdBL.

Module QdBM.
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
Import QcKc QaKh QdBL Q1H Qtj Qvg Qyl Qah QU Qcz Qow QuS Qm5 Qf7 QaD QJ8 QQ QwA QbS Qqk QJ Qac QN QyE QQ9.
Import Qa4s QcuZ Qce QaE.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YzF bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcz.finish_body).

Definition YgoV en s parent(prev:word 64):Prop:=
exists p u o,(p=Yji \/p=YkE) /\reached body en p s /\
evaluate(p,s)=(o,u) /\(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\
((~Good u /\return_view u parent prev) \/ (o=None /\~Ywl u scratchStart(w2n prev))).

Lemma YjGk en s last result parent prev kind:
mapped s ->YD s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached body en YdO s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
evaluate(YdO,s)=(Some result,last) ->~Good last ->
(forall rv,result=panSem.Return rv ->exists y,Boundary y /\Yl y=Yl last) ->
return_view last parent prev ->YgoV en s parent prev.
Proof.
intros M A Cur K NC At Before After Result Dispatch Bad Packet View.
destruct(Ygl4 start bs pl rows n bo arr tx log buf msg fence first packet address
s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t & r & Run & Lost & Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H & _)|(-> & _ & exn & ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.

assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
((~Good u /\return_view u parent prev) \/ (o=None /\~Ywl u scratchStart(w2n prev))) ->YgoV en s parent prev).
{ intros u o Pick OK Fail;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yji,u,o;exact(conj(or_introl eq_refl)(conj Arm(conj Pick(conj OK Fail)))).
- exists YkE,u,o;exact(conj(or_intror eq_refl)(conj Arm(conj Pick(conj OK Fail)))). }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-.
destruct Cases as[(E & _)|(_ & Eq & _)];[discriminate E|subst last].
exact(Transfer u(Some q)Pick Flow(or_introl(conj Lost View))).
- refine(Transfer u None Pick(or_introl eq_refl)_).
destruct Flow as[->|(exn & ->)].
2:{ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_ & Release & rv & ->)|(E & _)];[|discriminate E].
destruct(classic(Ywl u scratchStart(w2n prev)))as[Range|No];[|right;auto].
destruct(YaNS s last _(proj1 M)Dispatch)as(Evr & Cvr).
destruct(Packet rv eq_refl)as(y & (((((e & r & tail & root & stack & Live & Nest & Spill & _) & Inv) & _) & _) & _) & Y).
pose proof(proj1 Live)as(Act & Rc & _);unfold YD in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as <-.
unfold YD in A;rewrite A in Act;injection Act as <-.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(Ay & Cy & _).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l & _ & (Fy & _) & _) & _).
assert(Full:Ycp last parent prev)by(change(Ycp(Yl last)parent prev);rewrite <-Y;exact Fy).
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
assert(Et:YD last parent)by(unfold YD;rewrite Evr;exact A).

assert(Eu:YD u parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(choice,s)(proj1 M)ltac:(vm_compute;reflexivity)None u Pick);exact A. }
left;split.
2:{ refine(YbAS u last parent prev _ View).
exact(YfHl u t last parent prev _(YP _ _ _ _ Pick M)Fr Ev Gap Range Run Release). }
intro Ok;apply Bad.
exact(Yj1c bs pl rows n bo arr tx log buf address msg fence first lo Before After u t last parent prev _
(YP _ _ _ _ Pick M)Fr Eu Ev Et Full Gap Range Run Release Ok).
Qed.
End Cleanup.
End QdBM.

Module QdBN.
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
Import QblD QaXU Qas QY QatP QcW QaE QOg Qac QmP QN QdO.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma YkL8 {F}(s u:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf address msg fence first lo:
Y7i bs pl rows n bo arr tx log buf msg fence first s ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->
YD s child ->YD u parent ->
Yl u=Yl(Ye2 s parent previous) ->
packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & Old)Cur(Pa & Pr & Ki & Ms)Act New Frame Safe.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).

assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Unique:forall e,YD u e ->e=parent).
{ intros e H;unfold YD in H,New;rewrite New in H;now injection H. }
split;intros e E;rewrite(Unique e E);[|exact Safe].
intros l data cap Slot Data Cap Small Cold.
unfold Yj in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Old l data cap Slot Data Cap Small Cold)as(Fit & owns & Rt & O).
split;[exact Fit|exists owns;split;[|exact O]].
apply(Yiz s u bs tx msg fence first owns Rt Dom(f_equal(@be 64 F)Frame)).
- intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity.
- intros;now rewrite Mem.
Qed.
End QdBN.

Module QdBO.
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
Import QaKh Q1H Qtj QaXU Qpa QcuW Qbnx Qa4s Q8i Q9E QbM Qas QY QU QBk QuS Qm5 QcW Qf7 Qcc QaE QbQ Qm4 QaD QQ QKc QOg QwA Qqk QTV Qac Qni QeX QN QdO Qet.
Import QbTB Qvg Qa5v QblD Qbpy.
Import QcuX Qa05.
Import QcJc Qba6 QbTA Qad.
Import Qbnw QcH.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Definition YhvS(start:S)kb(u:S)parent previous:Prop:=
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Ycp u parent previous /\
(Y8s u parent msg \/ ~YaPc u).

Theorem YhvT(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
YaK x child rec((parent,previous)::rest) ->YjD x s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->G s ->Y7i bs pl rows n bo arr tx log buf msg fence first s ->
YD s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent previous kind message ->w2n child+280<=w2n previous ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 s parent previous) ->
Ya u(strlit "child")child ->
(p=Yji \/p=YkE) ->evaluate(p,u)=(o,v) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->
~Good v ->(exists ws item,YaA x ws item /\YaA s ws item) ->
YH6 x parent msg /\YhvS start kb u parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint & c & r & par & prev & kind0 & m & Stack & Link & Kind & Above & Saved &
Fr & Low & Gap & Parent & Buf & SO & C & Pk & Logs & Floor & _)Act Cur(Pa & Pr & Ki & Ms)Ahead Pl Bo Frame Ch Which Arm Flow ViewEnd Layout Active Lost Caches.
pose proof Stack as(Ev & Rc & _);unfold YD in Ev,Act;rewrite Act in Ev;injection Ev as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof Link as(P0 & P8 & _);rewrite Pa in P0;injection P0 as <-;rewrite Pr in P8;injection P8 as <-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yae true::Yie) ->
FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YuC;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame
(YOp s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yab u parent).
{ apply(Yio s u parent);[rewrite(f_equal(@globals _ _)Frame : globals u=globals(Ye2 s parent previous));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycn u bs tx msg fence first[(parent,previous)]).
{ eapply Y8R;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as <- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:Ycp u parent previous).
{ apply(YmX s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h & H & B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yt2 u parent fence)by(unfold Yt2,Yj;rewrite Mem;exact Floor).
pose proof(YaLo start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
pose proof(YcCK start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Layout)as Lu.
enough(BadStart:Y8s u parent msg \/ ~YaPc u).
{ exact(conj(YhI9 x s u parent previous msg Prot Frame Caches(proj1(proj1 Iu))Fr Pu BadStart)
(conj Lu(conj Pu BadStart))). }
destruct(classic(Y8s u parent msg))as[Conflict|Clear];[now left|right].
destruct(classic(YaPc u))as[Capacity|Small];[exfalso|exact Small].
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YD in E,A.
rewrite A in E;injection E as <-;exact Clear. }
destruct Which as[->| ->].
- destruct(Ya4a s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first
Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
destruct(YfXi start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
s u a c child parent Joint Act Mu Ch Fr(proj1(proj1 Ic))View Lu Roll Account)as(La & Lc).
exfalso;apply Lost.
pose proof(YfXk start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
s u a c child parent previous Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero Pu View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws & item & L & _ & _ & _ & _ & (Cache & _) & _).
exact(Ye0Z c v Yy8 parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws(ex_intro _ item Cache))Ok).
- destruct(YbOv head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)
as(c & Succ & Tail & Mc & Bc & Ic & FC).
destruct(YfbZ start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
u c child parent previous Mu Fr Above Ch Iu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Active Lu Succ)
as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro Ok;apply Lost.
destruct Lc as(ws & item & L & _ & _ & _ & _ & (Cache & _) & _).
exact(Ye0Z c v YtA parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws(ex_intro _ item Cache))Ok). }
destruct(Yhec start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
Before After Mu Fr Above Ch Iu Cu Pu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Lu Succ(proj1(proj1 Ic))Gu0 Bad)as(hp & Hhp & Missing).
apply Missing.
refine(YgVz u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu
(YSk s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h & _ & _ & _ & Ptr & Al & Max & _).
unfold Yo in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as <-.
exact(Yc6j u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
Qed.
End Return.
End QdBO.

Module QdBP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaWV QbwR QLW Qave QanK Qvg QaQy QbGV QI4 Qjf Qfq QaK Qdi Qa1 Qca QaE QRg Qsg QQ QbS Qbp QaH QcO Qzr Qor QJ Qac Qag QTj Qaa QN Q8x QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem Ylra input ctxt s0 clock0(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock clock0 s0 in
let s:=dec_clock x in
reached QG.entry_call start YU s ->
mapped x ->YuN start x bs tx msg fence first ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
evaluate(YU,s)=(None,t) ->source_work YI YU s=Some k ->
YwV t r p ->YVg x t pl bs msg r p ->Yqy s t k YbB0.
Proof.
intros D start s At M(((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _)
(ws & item & _ & _ & _ & _ & Loc & (Cache & _) & _)Run Work Edge Bad.
pose proof(proj1 Live)as(Ev & Cur & _).
pose proof Cache as(hp & H & A & Max & _).
destruct(classic(YbM s t k))as[Finish|Go];[now left|right].
destruct(Ynt s t k(proj1 M)Run Work)as[Finish|(pc & u & op & j & Pc & Fetch & Call & Grade & End & Cost)];[contradiction|].
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj
(YlC YU s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc)
(conj Call(conj End _))))).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz x ev rec Live)as Low.
assert(Fail:Yer en op ->Ydo en u ev rec ->False).
{ intros Price Bank.
assert(Bt:Ydo x t ev rec).
{ refine(YqN x u t ev rec _ Bank).
change(Qag.Yx(Yl t)=Qag.Yx(Yl u));now rewrite End. }
refine(YaXn x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest
(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad).
change(cache_step x(Yl t)pl bs msg);rewrite End.
exact(YgGu en u ev rec hp ws item pl bs msg op Cache Loc H Price Fetch M Fr Low Gap(proj1 Live)Call). }
assert(No:~(w2n op=53 \/exists c,w2n op=YED c)).
{ intro Test.
assert(Price:Yer en op)by(left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]).
apply(Fail Price).
change(eval en Yan=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c & Jump)].
- rewrite Data in Fetch.
exact(Yamj input ctxt s0 clock0 en u ev rec D
(Yn _ _ _ _ _ _ At(YlC YU s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc))
Fetch M Fr Gap Live Call).
- rewrite Jump in Fetch;exact(Yaj2 c en u ev rec Fetch M Fr Gap Live Call). }
split.
- destruct(Ypr(w2n op))eqn:C;[|exact(YbLp op C)].
exfalso;apply(Fail(or_introl(YaTp op C))).
exact(YaVk en u ev rec hp(w2n op)C Fetch M Fr Low Gap H Max Live Call).
- split.
+ intro E;exact(Fail(or_intror(or_introl E))(YaqZ en u ev rec op E Fetch M Fr Gap Live Call)).
+ split.
2:{ exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))). }
intro Short;apply(Fail(or_intror(or_intror Short))).
destruct Short as(other & Active & Test);unfold YD in Active;change(YD x other)in Active.
unfold YD in Active,Ev;rewrite Ev in Active;injection Active as <-.
exact(YatK en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End QdBP.

Module QdBQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QuN Qig QbwR QcHV QbKk Qf3 Qpx QbjJ Qave QanK Qvg Q8y Qcuy QaQy QbGV QdA Qah QR6 Qjf Qfq QaK Qa1 Qca QaE QaD QQ QSC QoI QbS Qbp QjM QJ Qac Qag Qaa QN QG Qad QQQ Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem Ylrc input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped x ->reached QG.entry_call start YU(dec_clock x) ->
FLOOKUP(globals x)Yd2=Some(ValWord kb) ->Y7 x ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n pl+64<=w2n bs ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbL start x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YwV t r p ->YVg x t pl bs msg r p ->
Yqy(dec_clock x)t j Ya1S ->Yqy(dec_clock x)t j YaFf.
Proof.
intros D start M At Key Arena Before After PL((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _) & Pre & _)
BufHead Layout Edge Bad[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj(conj Other _)_)))))).
all: pose proof(proj1 Live)as(Ev & Cur & _);
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _);
pose proof(Ycz x ev rec Live)as Low;
pose proof(Yn _ _ _ _ _ _ At Site)as Hit;
change(eval en Yan=Some(ValWord(n2w(w2n op))))in Fetch;
intro Test.
all: assert(Fail:Ydo en u ev rec ->cache_step en u pl bs msg ->False)by(
intros Bank Keep;
assert(Bt:Ydo x t ev rec)by(refine(YqN x u t ev rec _ Bank);
change(Yx(Yl t)=Yx(Yl u));now rewrite End);
refine(YaXn x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest
(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad);
change(cache_step x(Yl t)pl bs msg);rewrite End;exact Keep).
- destruct(YeHo input ctxt s0 k en u ev rec(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo kb
D Hit Test Fetch M Fr Gap Live(owned_packet_frame x en _ _ _ _ _ eq_refl Pre)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Key Call)
as(ws & item & Cache & Late).
apply Fail.
+ destruct Test as[E|E];rewrite E in Fetch.
* exact(YRA input ctxt s0 k en u ev rec(n2w 64)D Hit ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call).
* exact(Yapw input ctxt s0 k en u ev rec D Hit Fetch M Fr Gap Live Call).
+ destruct Layout as(w & q & _ & _ & _ & _ & Loc & (Old & _) & _).
destruct(live_cache_unique en ws item w q Cache Old)as(-> & ->).
pose proof Cache as(h & H & _).
exists h,ws,item,item;split;[exact H|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|exact Late]]]].
- destruct BufHead as(e & a0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold YD in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
destruct Pre as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
destruct Layout as(ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _).
pose proof Cache as(hp & H & _).
pose proof Hit as HitSite;clear Hit.
assert(Facts:Ydo en u ev rec /\
(forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\
forall a,w2n a+8<=scratchStart ->memory u a=memory en a).
{ destruct Test as[Hit|(rev & Hit)];rewrite Hit in Fetch.
- exact(conj(YaIB en u ev rec Fetch M Fr Gap Live Buf Arena Call)
(proj2(YbKh en u ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Call))).
- exact(conj(YaXB input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Gap Live Buf Arena Call)
(proj2(YbLl input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Low Gap Live Buf Arena Call))). }
destruct Facts as(Bank & Keys & Keep).

apply(Fail Bank).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(YdBu en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
+ unfold Yo;rewrite Keys by(cbn;tauto);exact H.
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 M)eq_refl _ _ Call).
+ intros a _;apply Keep.
Qed.
End QdBQ.

Module QdBR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qig QbKk Qbii Qj2 QhR Qpx Qave QbjR QanK Qvg Qcuy QaQy QbGV QdA Qah Qau Qjf Qfq Qan QaK Qa1 Qca QaE Qqd QQ QbS Qbp QJ Qac Qag Qaa QN QG Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem Ylrd input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->mapped x ->reached QG.entry_call start YU(dec_clock x) ->
Y7 x ->Yln x ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbL start x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YwV t r p ->YVg x t pl bs msg r p ->
Yqy(dec_clock x)t j YaFf ->Yqy(dec_clock x)t j YarW.
Proof.
intros D start M Mx At Arena Meter Sponge PL((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & _) & _) & Pre & _)
BufHead(ws & item & _ & _ & PW & _ & Loc & (Cache & _) & _)Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Yl4 en(w2n op)))as[Test|No].
2:{ destruct(YaCs en(w2n op)No(YcWU _ _ Other))as[In|(_ & Fail)];[exact In|].
exfalso;exact(proj2(proj2(YpZ x en Meter eq_refl))_ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(Ycz x ev rec Live)as Low.
pose proof(Yn _ _ _ _ _ _ At Site)as Hit.
destruct BufHead as(e & r0 & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L))as E;unfold YD in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en Yan=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_ & (_ & _ & _ & _ & _ & _ & _ & BT & TF & FM & _) & _).
pose proof Cache as(hp & H & _ & Max & _).
pose proof(YQB start en M(Yad guestAst _ s0 D)Hit)as KR.
destruct(Yadz input ctxt s0 k en u(w2n op)ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap H Max Call)
as(_ & Keys & Keep).
destruct(YbPd input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)
as(Bank & _).
assert(Bt:Ydo x t ev rec).
{ refine(YqN x u t ev rec _ Bank).
change(Yx(Yl t)=Yx(Yl u));now rewrite End. }
refine(YaXn x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest
(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad).
change(cache_step x(Yl t)pl bs msg);rewrite End.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
refine(Yemf en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact H.
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Mx)eq_refl _ _ Call).
- intros a A Bound;apply Keep;lia.
Qed.
End QdBR.

Module QdBS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qkh Qf3 QhR QEj Qazo Qpx Qart Qave Qa4o Qbnu QaBZ QanK QbpE Qbud Qvg Q8y QbjT QaQy QbGV QbwX QdA Qas QY QT Qau QR6 Qjf QcK QaK QZ Qa1 QaE Qaj QaD Qpb QQ Qbp QqM Qai QJ Qac Qaa QN QG Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem YlrG input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
YdU s ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock sys ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->

Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
YblF s t pl bs msg.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)Fetch Call.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad guestAst _ s0 D)as Base.
assert(Align:YhM s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->
Ydo s t ev rec /\YeG s t bs tx msg fence first /\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(Yzf ev rec i Fr Gap Choice)as(Unt & Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YQ5 ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ycae input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand
(YIO s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt & Obs) & _).
intros q v Edge.
refine(YaXn s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 Xt)Obs _ Edge).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(proj1(proj1(proj2 X)))as(tab & keys & nodes & ord & max & size & stride & Name & _).
assert(O:YdW s ev(ev+n2w 88)%w)by(left;exists tab;split;[exact Name|now left]).
destruct(YDs s root stack ev rec tail l hp N X Hp Hi _ O ltac:(rewrite Off by lia;lia))
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:(ev+n2w 88)%w<>(ev+n2w 32)%w /\(ev+n2w 88)%w<>(ev+n2w 40)%w).
{ split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
destruct(Yd22 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb _
D M Base Root Site Cut U P After Fr Gap Lo(proj1 Live)Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)as((ws & item & Old & Late) & _).
destruct Layout as(w & z & _ & _ & _ & _ & Loc & (Cache & _) & _).
destruct(live_cache_unique s ws item w z Old Cache)as(-> & ->).
exists hp,ws,item,item;split;[exact Hp|split;[exact Old|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.

Theorem Ylrh input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yln x ->YwV t r p ->YVg x t pl bs msg r p ->
Yqy s t j YaZK ->Yqy s t j YaZO.
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Edge Bad Pending.
refine(Ycch x t j pl bs msg r p YaZK(fun v=>v=93)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YlrG input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(proj1(YpZ x en Fuel Eq))Sys(Yn _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call).
- change(YbT(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End QdBS.

Module QdBT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qkh QGw QDj QaeS Qazo Qpx Q4v Qbue Qave Qa4o Qbnv QbrC QanK QbpE Qbrs QbwP Qvg Q8y QbjT QaQy QbGV QdA Qas QT Qel Qjf Qan QaK QZ Qa1 QaE QuH QaD Qpb QhE Qp1 Qai QJ Qac Qaa QN QG Qeu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem Ylrw input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YbT s tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->YblF s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & LiveRows)
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & _)Fetch Call Saved.
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
unfold YD in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YQ5 ev rec a \/Yel ev rec a) ->Yen ev rec a ->
cellP s ev rec a(memory s a) ->
Yfe s t tx msg /\Ydo s t ev rec /\YeG s t bs tx msg fence first /\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+ refine(proj2(proj1(Ycaw input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+ exact(Ycaa input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Yc5Q input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a
D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(YjR s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0 & Hand0 & Unt0 & Rx0 & Cell0).
assert(Clear0:Yel ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_ & ((Xt & _) & Obs) & _).
pose proof(proj1(YdPI input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix LiveRows Fetch Call))as Ct.
intros q v Edge.
refine(YaXn s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N Xt Obs _ Edge).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact(proj1 Ct)]]]].
Qed.

Theorem Ylre input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YbT x tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yek bs tx msg fence first x ->YwV t r p ->YVg x t pl bs msg r p ->
Yqy s t j YaZO ->Yqy s t j saved_self_left.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(Ycch x t j pl bs msg r p YaZO(fun v=>v=71)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Ylrw input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor _ Before After
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
Fetch Call(YmY bs tx msg fence first x en Eq Read)).
change(YbT(Yl en)tx);rewrite Eq;exact Fields.
Qed.
End QdBT.

Module QdBU.
Import Qtj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QhR QEj Qazo Qpx Qtj Q84 Q4v QbYk Qpa Qave Qbnv QanK QbYg Qto Qbt9 Qvg Q8y QbjT QaQy QbGV QdA Qas QT QR6 Qan QuV QcK QaK Qa1 QaE QaD Qpb QQ Qai QJ Qaa QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem Ylrx input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
Yek bs tx msg fence first s ->

storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YblF s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time(((Bank & Xs) & Chain) & _)Copy(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct Bank as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
assert(LocalG:Ybq s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Before)(conj(proj1(proj2 Before))(fun _ _=>eq_refl))). }
destruct(YcxI input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ _ Site) (or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows LocalG Fetch Call)
as(_ & _ & RowsT & Pt & next & Ct & GapT & LocT & Carry).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(YaWd input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)
as((Xt & Obs) & _).
intros q v Edge.
refine(YaXn s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 Xt)Obs _ Edge).
exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))).
Qed.

Theorem Ylrf input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yln x ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
Yek bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YwV t r p ->YVg x t pl bs msg r p ->
Yqy s t j saved_self_left ->Yqy s t j YaZM.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib PL B After O BA Low KeyGap Early Before Key Ready Layout Edge Bad Pending.
refine(Ycch x t j pl bs msg r p saved_self_left(fun v=>v=84)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Ylrx input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys(Yn _ _ _ _ _ _ At Site)Time
(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)
(proj1(YpZ x en Fuel Eq))
(YoT bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)
SP Nib PL B After O BA Low KeyGap Early Fetch Call
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_
(YmY bs tx msg fence first x en Eq Ready)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End QdBU.

Module QdBV.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QcaM Qcuo QcaR QbTh Qcuq QcaS QbGI Qan5 QaIM Q1H QaeS QhR QEj Qazo Qpx Qaf6 Qtj Q84 Q4v QbGT Qpa QblB Qave QanK QbYg QbYh QaH3 Q8u Qvg Q8y QbjT QaQy QbGV Quw QdA Qas QT QR6 QeJ Qan QuV QatP QoU QcK QaK QZ Qa1 Qcc QaE QaD Qpb QQ QbS Qai QJ QeR QeX Qaa QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YjwM input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->YfO s tx ->YbS s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yxz s ev msg bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YblF s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct(Ya94 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)Target)
as(cm & target & Ptr & Cell & SlotSafe & Lookup).
destruct Target as(pm & addr & Ep & Ec & K0 & _).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct(YjR s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:YJz ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0 & Live0 & Safe).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:Ygj bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(YaQ8 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(YdEP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s ev)items ws cache(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)
as(Stt & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
destruct(YcrD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
intros q v Edge.
refine(YaXn s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))). }
intros watch(Obs & Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch /\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i & I & ->)|Hi];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(Ybuc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all: intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.

Theorem YieZ input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->YfO s tx ->YbS s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YcjR s ev bs tx msg fence first ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YblF s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res & Pack) & Clear & Capacity).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
pose proof Target as(pm0 & addr0 & P0 & C0 & K0 & Linit).
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)
(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))
as(cm & target & Ptr & Cell & SlotSafe & Account).
rewrite Ptr in P0;injection P0 as <-;rewrite Cell in C0;injection C0 as <-.
destruct(YjR s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:YJz ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YJ1 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0 & Live0 & Safe).
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items & Rows & Both).
assert(Sep:Ygj bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(YaQ8 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ydpj input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target(YcJ s ev)items ws cache(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)
as(Stt & _).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Limit & _).
destruct(YcjP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)
as(_ & _ & _ & _ & _ & next & Ct & _ & _ & Carry).
intros q v Edge.
refine(YaXn s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))). }
intros watch(Obs & Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch /\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i & I & ->)|Hi];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(YcjQ input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target initial ws cache watch
D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)
Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all: intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.

Theorem Ykwz input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YblF s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E & _).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm & addr & Ptr & Cell & [K|K] & Place).

- refine(YjwM input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.

- refine(YieZ input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key
(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
Qed.

Theorem Ylrg input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yln x ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->
G x ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
Yek bs tx msg fence first x ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YwV t r p ->YVg x t pl bs msg r p ->
Yqy s t j YaZM ->Yqy s t j YaZN.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Good Ready Layout Edge Bad Pending.
refine(Ycch x t j pl bs msg r p YaZM(fun v=>v=85)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq
(Ytk start x en Eq Le Bank)Sep)as(((H & Xs) & C) & _).
destruct H as(ev & rec & tail & root & stack & Exec & N & Spill & _).
pose proof(proj1 Exec)as(Ev & Cur & _).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l & X) & _).
refine(Ykwz input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys(Yn _ _ _ _ _ _ At Site)Time Chain N X(C ev rec tail Chain)
(proj1(YpZ x en Fuel Eq))
(YoT bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)
SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_ Older Above Stop
(YmY bs tx msg fence first x en Eq Ready)
(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End QdBV.

Module QdBW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qig Qcte QcH Qatc Qavd QaIM QbJZ QblD Qf3 Q1H QhR Qazo Qpx Qave QblL QanK QbYh Qvg Q8y QbjT QaQy QbGV QdA Qas Qah Qga QcK QaK Qa1 QaE QbQ QaD QQ QbS Qbp Qab QJ Qac Qaa QN QG Qad Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem Ylrb(start x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
mapped start ->reached QG.entry_call start YU s ->
Y7 x ->Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->Yln x ->
YwV t r p ->YVg x t pl bs msg r p ->
Yqy s t j YaZN ->Yqy s t j saved_log_left.
Proof.
intros s M At Ax Good La Before After Sep Bank Fuel Edge Bad Pending.
refine(Ycch x t j pl bs msg r p YaZN(fun v=>160<=v<=164)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
pose proof(YiR start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq La)as Layout.
assert(Arena:Y7 en)by(change(Y7(Yl en));rewrite Eq;exact Ax).
pose proof(proj1(YpZ x en Fuel Eq))as Copy.
assert(Ready:YaIi en bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(YaIi en bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(YcGN en bs pl rows n bo arr tx log buf address msg fence first lo(proj1 Head)(proj1(proj2 Head))).
refine(YcWR start en bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(YdVE en bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(Ytk start x en Eq Le Bank)as Bn.
destruct(YyZ start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)
as(((B & Xs) & _) & (P & Rt & _) & _).
destruct B as(ev & rec & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
assert(Buf:Yab en ev).
{ destruct Bn as(e & rr & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold YD in E,Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
destruct(Yub en ev Buf Arena(Copy ev Ev))as(H32 & H64 & Gas & Align & _).
pose proof(Ybo en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):Ydp en ev)as Al.
destruct(YarU start en u root stack ev rec tail l(w2n op)_ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St & Obs) & _).
intros q v Park.
refine(YaXn en u ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 St)Obs _ Park).
destruct Layout as(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Rows).
destruct Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep0).
pose proof X as(_ & (Act & _) & _ & L88).
pose proof(YeGG en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ws item Act L88 Ev(proj1 Ready)Cache Lay)as Storage.
destruct(Y3N start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_ & Bs & Ts & Keep & _ & stop & Ptr & A & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & Be & _).
exists hp,ws,item,item;split;[exact(proj1 Lay)|split;[exact Cache|split;[exact Loc|split;[intros F Away _;exact Away|]]]].
destruct Cache as(h & H & _ & _ & Low & C).
pose proof(proj1 Lay)as H0;unfold Yo in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact A|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(Yh4 en u hp stop ws item C(proj1 Bounds)_ D Be _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,en)(proj1 Men)eq_refl _ _ Call).
- intros base len a Region Fit;apply Keep;right;exists base,len;auto.
Qed.
End QdBW.

Module QdBX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaht QbpG QauF QaIM Qf3 Q1H Qazo Qpx Qa8v QbrD Q4v Qave QbrE QblL QanK Qvg Q8y QbjT QaQy QbGV QdA Qas QT Qan QaK Qa1 Qca QaE Qaj QuH QaD Qpb Qp1 QQ Qbp Qab Qai QJ Qac Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Opaque dispatcher.

Theorem Ylrl input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->Yq4 msg tx s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log builder msg fence first t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yez bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->
Yek bs tx msg fence first s ->YblF s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post
(((B & Xs) & Chain) & _)
(Ix & (ev & rec & aa & ak & Fr & Lo & Gap & St & L) & e & r & _ & _ & Se & Buf)
Fetch Call Saved.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc & Marks & _).
destruct B as(c & cr & tail & root & stack & Live & N & Spill & _).
pose proof(proj1 Live)as(E & R & _).
pose proof St as(Ev & Cur & _).
pose proof(proj1 Se)as Ee.
unfold YD in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l & X) & _).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YcxE input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)
as(Pres & Et & Ct & Keep).
destruct(YdPy input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)
as((Msg & Mark) & _ & Slot & High).
destruct Post as(_ & (et & rt & atab & ktab & _ & _ & _ & Stt & Tables & _ & Links) & _).
pose proof Stt as(Epost & Cpost & _).
unfold YD in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
intros q v Edge.
refine(YaXn s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N Stt _ _ Edge).
- intros a([(i & I & ->)|HiA] & Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- pose proof(YcOk s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call)as Step.
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)
as(ws & item & items & Placed & Gap0 & Common & Prefix).
pose proof(proj2(Step ws item items Placed Gap0 Common Prefix))as PostCache.
destruct Layout as(w & row & _ & _ & _ & _ & Position & Original & _).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists hp,ws,item,item;refine(conj Hp(conj(proj1 Original)(conj Position(conj _(proj1 PostCache))))).
intros F Away _;exact Away.
Qed.

Theorem Ylq9 input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:
let s:=dec_clock x in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->Yek bs tx msg fence first s ->Yq4 msg tx s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo s ->
YbL start s ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
YwV t r p ->YVg x t pl bs msg r p ->
Yqy s t j saved_log_left ->Yqy s t j Yb93.
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad
[Finish|(pc & op & u & Pc & Fetch & Site & Call & End & Other)];[now left|right].
set(en:=Ybj(Ya2 s)pc)in *.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
refine(Ylrl input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After
(Y56 msg tx s en eq_refl Orders)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good)
(YiR start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YyZ start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl
(Ytk start s en eq_refl(N.le_refl _)Bank)Sep)
(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)
Fetch Call(YmY bs tx msg fence first s en eq_refl Ready)r p(YaCx t u r p(eq_sym End)Edge)_).
destruct Bad as[No|[(ev & Act & Fail)|Fail]].
- left;intro E;exact(No(YaCx en x r p eq_refl E)).
- right;left;exists ev;split;[exact Act|].
intro Hi;apply Fail;intros q Above;rewrite(f_equal memory End:memory t=memory u);exact(Hi q Above).
- right;right;intro Keep;apply Fail;change(cache_step x(Yl t)pl bs msg);rewrite End;exact Keep.
Qed.
End QdBX.

Module QdBY.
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
Import QaKh QbYn Qcjq Qc09 QcaW Qr2 QaIM Q1H Qtj Q4v Qpa Qvg QaQy Qcjr QaIu QY Qcz Qa1 QaN QaD QQ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YzF bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcz.finish_body).

Theorem Ylrk x y r p:
mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->
Yek bs tx msg fence first x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(YU,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->
YcC1(dec_clock x)y r p msg(fun _ _=>True) ->
YcC1(dec_clock x)y r p msg(fun en z=>
Yaz3 en z pl bs /\
exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yj en ptr 16=panSem.Word(n2w 2)).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache
(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & _ & Park & Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(Ybpb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
assert(Write:Yaz3 en z pl bs).
{ refine(YgD5 start x y en z bs pl rows n bo arr tx log buf address msg fence first lo kb Mx Iter Cx Cy Cache _ NoCache).
intros q End;apply Tail.
destruct(proj1(proj1(proj1(proj2(proj2 Bx)))))as(hp & _ & _ & _ & _ & _ & Cap & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Cap;lia. }
split;[exact Write|].
destruct Rows as(child & rec & parent & prev & kind & message & rest & Chain & Link & Nk & Ahead & Cur & Tag & JointRows).
destruct(classic(kind=n2w 2))as[->|Kind];[exists rec;auto|].
destruct(YeTS start bs pl rows n bo arr tx log buf msg fence first packet address
x en child rec _ parent prev kind message Bx H Chain Link)as(Act & LinkEn).
exfalso;refine(Ygvv bs pl rows n bo arr tx log buf address msg fence first lo
start head x en z child rec parent prev kind message rest result cell dir floor packet stop kb
Bx Chain H Before After Me Ge _ Act Cur LinkEn Ahead Fence Pl Bo Ce Kind _ Run Write).
2:{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
assert(L:YgG bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(Yxi bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_ & Active) & _).
destruct(Active child(proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(YaH _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
destruct(Ydng start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en(path_mapped _(dec_clock x)_ _ Mx At)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)
as[(Entry & Live)|(ptr & Rc & Two)].
- exact Entry.
- rewrite Cur in Rc;injection Rc as <-;rewrite Tag in Two;exfalso;apply Kind;now injection Two.
Qed.
End Cleanup.
End QdBY.

Module Qc36.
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
Import QaKh QbYn QcaX Qa4p Qc1a Qr2 QaIM Q1H Qtj Qada Q4v Qpa Qbnx QTz Qvg QaQy Qcjr QaIu QdBY QY Qcz QZ Qa1 QaN QaD QQ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YzF bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcz.finish_body).

Definition Yhep x en z:Prop:=
Yaz3 en z pl bs /\
exists child rec parent prev message result rest,
Yq9 x en child rec parent prev(n2w 2)message rest /\
YBl bs pl rows n bo arr tx log buf msg fence first en /\
evaluate(body,en)=(Some result,z) /\
YOl head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en z child rec parent prev message result.

Theorem YlrC x y r p:
mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->
Yek bs tx msg fence first x ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
evaluate(YU,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->
YcC1(dec_clock x)y r p msg(fun _ _=>True) ->
YcC1(dec_clock x)y r p msg(Yhep x).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost.
destruct(Ylrk start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x y r p Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost)
as(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & (Write & ptr & Rc & Two) & Park & Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(Ybpb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
split;[exact Write|].
destruct(YWR start x ep en(proj1(proj2 Bx))Test Same H)
as(child & rec & parent & prev & kind & message & rest & Target).
pose proof Target as(Chain & Link & Nk & Fc & Rlo & Rhi & Ahead & Fr & Gap & Act & Cur & Lk).
rewrite Cur in Rc;injection Rc as <-;rewrite(proj1(proj2(proj2 Lk)))in Two;injection Two as ->.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
pose proof(YaLo start x en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain H eq_refl Fr)as Bank0.
assert(L:YgG bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(Yxi bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_ & Active) & _).
destruct(Active child(proj1 Chain))as(prior & Reg & Fl & _);exists prior;exact(conj Reg Fl). }
pose proof(YaH _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep & Bank & Joint).
pose proof(YcLo start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en(path_mapped _(dec_clock x)_ _ Mx At)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)
Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)
as Entry.
exists child,rec,parent,prev,message,result,rest;refine(conj Target(conj Entry(conj Run _))).
apply NNPP;intro Fail.
assert(Le:YgG bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(w & t & ls & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor).
exists prior;split;[now exists rn,ls|exact Floor]. }
pose proof(YfXd x en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest Me Ge Le Fit Before After Low Addr Bank0 Entry Target Flow Run Fail)as Keep.
destruct Write as(ws & item & (hp & _ & _ & _ & Base & _) & Early & Tab & EndTab & Bad).
unfold sourceBase in Base.
destruct Bad as[Change|(i & I & Change)];apply Change;unfold Yj;apply Keep;
try(cbn in I);rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Cleanup.
End Qc36.

Module QdBZ.
Import Qcs Qdj.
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
Import QGw QaKh QbYn QaW0 QbwU Qr2 QaIM Qf3 Q1H Qc1j Qtj Q4v Qbnx Qvg Qcjr Qc36 QY QT Qan QZ Qa1 QaD QQ Qa6 Qbp Qab Qai QJ Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YjM2 input ctxt s0 k lower sys head pre t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let lo:=w2n packet+96 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys YU(dec_clock pre) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YzF bs pl rows n bo arr tx log buf address msg fence first lo start pre ->
Yek bs tx msg fence first pre ->
Yfj pre bs pl rows n bo arr tx log buf address msg fence first lo ->
forall r p,~YcC1(dec_clock pre)t r p msg
(Yhep head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre).
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder
Fit Low Addr Pl Bo G Layout Bx Ready GoodX r p
(mid & ep & en & z & result & At & X & Epi & Test & Same & Hit & Run & Exit & Tail & Q & Park & Damage).
destruct Q as(Write & child & rec & parent & prev & message & ret & rest & Target & Entry & Finish & Normal).
rewrite Run in Finish;injection Finish as <-.
pose proof Target as(Chain & Link & Nk & Fc & Rlo & Rhi & Ahead & Fr & Gap & Act & Cur & Lk).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Sys)SysIter)as Mp.
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo pre(dec_clock pre)eq_refl GoodX)as Old.
destruct(Ybpb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
pre mid ep en Mp G Layout Bx Old Fit Before After Low Addr X Epi Test Same)
as(Me & Ge & Ce & H & R & Cache & Rows).
pose proof(YaLo start pre en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo
Bx Chain H eq_refl Fr)as Bank0.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv & T & _)|E];[left;now exists rv|now right]. }
destruct Layout as(w & t0 & items & Work0 & _ & _ & _ & _ & _ & prior & (rn & Data) & Base0).
assert(L:YgG bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[now exists rn,items|exact Base0]. }
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address lo mid ep(path_mapped _ _ _ _ Mp At)
(Yxi bs pl rows n bo arr tx log buf address msg fence first lo pre mid X L)
Before After Low Addr Epi)as Restore.
pose proof(Ygn pre mid en tx msg(Ygl pre mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
assert(Matched:Yj pre child 112=panSem.Word message).
{ apply NNPP;intro Bad;apply(YaGp pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct Write as(ws & item & C & Early & Tab & EndTab & Bad).
destruct Ce as(w1 & t1 & ls & Work & _ & _ & _ & Pref & _).
destruct(live_cache_unique en ws item w1 t1 C(proj1 Pref))as(-> & ->).
assert(BaseWs:88<=w2n ws).
{ destruct C as(_ & _ & _ & _ & Bound & _);unfold sourceBase in Bound;lia. }
pose proof(Ygsy ws input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Work BaseWs ltac:(lia)ltac:(lia)M0 Base Sys(Yn _ _ _ _ _ _ SysIter Hit)
U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder(proj1(proj2 Bx))H Calls R
(proj1 Ready child(proj1 Chain))Matched Entry Target Normal Bank0 Pl Bo Flow)as Keep.
destruct Bad as[Change|(i & I & Change)];apply Change;unfold Yj;apply Keep;
try(cbn in I);rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
Qed.
End QdBZ.

Module QdB0.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qma QzZ QbKm Qax2 Qbgl Qave Qa5w QaQy QaRc QY Qgw Qia QZ Qf7 Qcc QaE QbS QTj QeX Qbh Qjp QnQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem suspended_pop(start s t:S)child top ev rec tail bs pl tx msg fence first:
YuN start s bs tx msg fence first ->
YaK s child top((ev,rec)::tail) ->
YSq bs tx msg fence first s ->Yw0 s msg ->
YD t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YdV s t ev rec ->cache_step s t pl bs msg ->
Yw0 t msg.
Proof.
intros(((e & cr & fs & root & stack0 & Ex & Nested & Spill & _) & All) & Reservations)Chain Old Clear Et Ct Obs
(hp & ws & item & next & Ptr & Live & Loc & Carry & New)r p
(e0 & rt & tl & (E0 & R0 & Sp) & Edge).
pose proof(proj1 Ex)as(E0' & Rc & _).
pose proof Chain as(Act & Cur & Ch).
unfold YD in E0';rewrite Act in E0';injection E0' as <-.
rewrite Cur in Rc;injection Rc as <-.
pose proof(Ylb _ _ _ _ Spill _ Ch)as Eq0;injection Eq0 as ->.
destruct(All _ _ _ Chain)as((label & _ & (_ & Full0 & _) & _) & _).
pose proof(Reservations _ _ _ Chain)as C.
inversion Nested as[|? stack ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Full:YxP s tail)by(intros q v I;exact(Full0 q v(or_intror I))).
assert(Prev:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest & Eq);injection Eq as <- <- <-;exact Sub. }
pose proof(Yo4 s t ev rec _ _ Prev
(proj1(Ypi _ _ _ _ _ N))Obs)as Post.
unfold YD in Et;rewrite Et in E0;injection E0 as <-;rewrite Ct in R0;injection R0 as <-.
pose proof(Ylb _ _ _ _ Post _ Sp)as Eq1;injection Eq1 as <-.
assert(Park:YwV s r p).
{ exists child,top,((ev,rec)::tail);split;[exact Chain|now right]. }
assert(Hi:YoX s t ev).
{ destruct(YaJ _ _ _ N)as(((_ & Roof & _) & Gap1 & _) & _).
change scratchEnd with 2965299200 in Roof.
intros q H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old r p Park)as((_ & _ & Log) & _).
destruct(Yatz root stack ev rec tail r p N Edge)as(prev & I & Fit & Bound & Pos).
destruct(Ylf _ _ _ _ _ N p prev I)as(Gap & Fr).
pose proof(Full p prev I)as Pk.
assert(Single:Ycn s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns & T & R);exists owns;split;[exact T|].
intros q v[Eq|[]];injection Eq as <- <-;apply R with(r:=prev);right;now right. }
intros[Bad|(l & L & Tiny)].
- refine(YbDs s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc _
Carry New(YZX s t ev p prev Hi Fr Gap Pk)Bad).
intro Fail;exact(Clear r p Park(or_introl Fail)).
- destruct Pk as(tab & k & n & o & cap & size & stride & Tab & _ &
(A & B & D & E & F) & (v & data & count & max & V & _ & _ & Room & _) & Lower & Above & _).
specialize(Above v V).
pose proof Fr as(_ & Roof & _);change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yj t q i=Yj s q i).
{ intros q i H End;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in L by lia;rewrite V in L;injection L as <-.
rewrite High in Tiny by lia;apply(Clear r p Park);right;exists v;auto.
Qed.
End QdB0.

Module QdB1.
Import Qcs Qdj.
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
Import QGw QcZI QaKh QbaZ QaW0 QbwU Qr2 Qazo Qtj Q4v Qpa Qc0S Q8i Qvg QaQy QaRc QdB0 Qa4l QT Qan Qa1 QaD QQ Qa6 Qbp Qab Qkv Qai QcO QJ Qac QN QG Qad QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Ylru input ctxt s0 k lower sys head pre t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let lo:=w2n packet+96 in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->
reached main sys YU(dec_clock pre) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->
storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YzF bs pl rows n bo arr tx log buf address msg fence first lo start pre ->
YzF bs pl rows n bo arr tx log buf address msg fence first lo start t ->
Yek bs tx msg fence first pre ->
Yw0 pre msg ->YcLg(dec_clock pre)t ->
cache_step pre t pl bs msg ->Yw0 t msg.
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL LogStart JournalEnd Output Array Height SP Nib OriginHead StorageOrder
Fit Low Addr PlFence BoFence G Layout(Sep & Bank & J) (_ & _ & Jt)Ready Clear Clean Cache.
pose proof(YmY bs tx msg fence first pre(dec_clock pre)eq_refl Ready)as(Located & Links & Saved & Matched).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Sys)SysIter)as Mp.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl G)as Gpre.
destruct Layout as(ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base0).
assert(LiveZ:YgG bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[exists rn,items;exact Data|exact Base0]. }
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 J)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B0 & _);change(w2n hp<=scratchStart)in Cap;lia. }
assert(Stack:Yce t).
{ destruct Jt as(_ & (ev & rec & aa & ak & Fr & Lo & Gap & St & _) & _).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
assert(Heap:exists hp,Yo t hp /\w2n hp<=scratchStart /\w2n msg+176<=w2n hp /\w2n tx+72<=w2n hp).
{ destruct(proj1(proj1(proj1 Jt)))as(hp & old & fresh & warm & Hp & _ & Cap & _ & T & F & A & B0 & _).
exists hp;split;[exact Hp|split;[exact Cap|split;lia]]. }
intros r p Edge Loss.
apply(YaGp _ Matched).
refine(Yg0K input ctxt s0 k lower sys head(dec_clock pre)t
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M0 Base Sys SysIter U P Time PL LogStart JournalEnd
Output Array Height SP Nib OriginHead StorageOrder
(Ytk start pre(dec_clock pre)eq_refl ltac:(change(clock pre-1<=clock pre);lia)Bank)
Located _).
refine(YeP6 bs pl rows n bo arr tx log buf address msg fence first start head pre t cell dir floor packet stop
Mp Gpre LiveZ Fit LogStart JournalEnd Low Addr PlFence BoFence Sep Bank J Links Limit Stack
(fun q v Park=>proj1(Saved q v Park))_ _).
- intros child rec parent prev tail Chain((A & C & _) & Obs & _)_ _ _.
refine(suspended_pop start pre t child rec parent prev tail bs pl tx msg fence first(proj1 Sep)_
(proj1(proj2(proj2 Ready)))Clear A C Obs Cache r p Edge Loss).
destruct Chain as(Ev & Cur & Spill);exact(conj Ev(conj Cur(Yim(dec_clock pre)pre _ _ _ eq_refl Spill))).
- destruct Clean as(mid & fin & ep & en & z & Site & Frame & Done & Finish & _ & Final & Epi & Test & At & Arm & Same & Visit & Exit).
assert(End:Yl t=Yl fin)by(rewrite Final;reflexivity).
pose proof(path_mapped _ _ _ _ Mp Site)as Mid.
pose proof(YP _ _ _ _ Epi Mid)as Me.
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mid
(Yxi bs pl rows n bo arr tx log buf address msg fence first lo pre mid Frame LiveZ)
LogStart JournalEnd Low Addr Epi)as Restore.
pose proof(Ygn(dec_clock pre)mid en tx msg(Ygl(dec_clock pre)mid tx msg Frame)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:Yfe z t tx msg /\ (Yu1 z msg bs ->Yu1 t msg bs)).
{ destruct Exit as[(v & R & Eq)|(ex & R & h & u & H & Catch & Ut)].
- apply(YdQs z t tx msg bs(YP _ _ _ _ R Men)Stack Heap).
left;exact(eq_trans End Eq).
- apply(YdQs z t tx msg bs(YP _ _ _ _ R Men)Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End Ut))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj(f_equal(@clock 64 _)Final)
(conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit(conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
Qed.
End QdB1.

Module Qc37.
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
Import QaFi QblE Qcvd Qab5 Qae7 Q2r Qr2 Qtj Qvg Qa5v Qas QY QT QU QOw Q7q QAU QTF Qjq Qcz Qap QaE Qoj QaD QQ QJ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.

Lemma YgPE(x y:state 64 F)child:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG child ->YLC x y child ->Layout x ->Layout y.
Proof.
intros Before After Fr R.
pose proof R as(G0 & D & B & _).
exact(YcbQ start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
Before After x y D B ltac:(intros;now rewrite G0) (Y6p x y child Fr R)).
Qed.






End Handler.
End Qc37.

Module QdB2.
Import asm.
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
Import QOF QcH Qam0 Q1H QbG7 Qa5K QbDu Qcj6 Qa4s Q8i QadU Qa5v Qas QY Qa2 QZ Qap QaE Qm4 QaD Qbr QQ Qcf Qac QN QBl Qai0 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yiiq(s t:S)ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
return_view t ev rec ->
(exists ws item,YaA s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow(v & l & Pz & Slot & Place & Post)Old Ok.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yyu s x ev rec Slots Bank)as Bk.
assert(Sx:Ya0 x ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
assert(PlaceT:YBC t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj v ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold Yax5;right.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite <-!K by auto;apply Place. }
assert(High:forall a,Yabs ev rec l a ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory z).
transitivity(memory x a).
- refine(Ydsj x z[Var Local(strlit "av")]ev rec l r Mx Fr Sx Gap Bk _ Push Flow a Small).
unfold YBC in *;unfold Yj in *;rewrite <-(f_equal(@memory _ _)End:memory t=memory z);exact PlaceT.
- apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;unfold Yabs in Small;
rewrite Yq in Eq by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbD k _(Ybw k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
pose proof Old as(ws & item & hp & H & A & Cap & _).
assert(Et:YD t ev)by(change(YD(Yl t)ev);rewrite End;exact Ez).
refine(Ye1h bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp hp Before After
Act Et _ _ Old(Ybj6 s t v ev rec l Fr Pz Slot(fun a Q=>Post a(or_introl Q))High)Ok).
- constructor;[exact H|unfold Yo;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|
apply K;cbn;tauto|apply K;cbn;tauto|exact(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx))|
exact(eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))|].
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;change(w2n hp<=scratchStart)in Cap;lia.
- intros k I;apply K;destruct I as[<-|I];[now left|right;apply in_or_app;now right].
Qed.
End QdB2.

Module QdB3.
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
Import QdB2 QbPe QblD Q1H QbTA Qba6 QbTB QcJc Qa4s Q8i QadU Qvg QabO Q9E Qas Qyl QU QBk QTm Qm5 Qap QaE QaD QQ QN Q8r Qai0 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yijk(start head u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:
let builder:=BuilderKeyBuffer buf in
let lo:=w2n packet+96 in
let Good:=fun s:S=>Yfj s bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yckc head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(Yyw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_view v parent previous ->~Good v ->
~(storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo).
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo
(Gu & Iu & Bank & Cu & Pu & Logs & Fu & ReservedLog & Clear & Capacity)Arm Ok ViewEnd Lost(Lu & Active).
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YD in E,A.
rewrite A in E;injection E as <-;exact Clear. }
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YoZ Yc0 YHC _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_ & Ic & Fields).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
pose proof(YP _ _ _ _ Succ Mu)as Mc.
destruct(YfbZ start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
u c child parent previous Mu Fr Above Ch Iu Cu Pu
Logs Fu Active Lu Succ)
as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro GC;apply Lost.
destruct Lc as(ws & item & L & _ & _ & _ & _ & (Cache & _) & _).
exact(Yiiq c v parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
Before After Mc Fr Low Gap Bc Ic Tail Ok ViewEnd(ex_intro _ ws(ex_intro _ item Cache))GC). }
destruct(Yhec start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb
Before After Mu Fr Above Ch Iu Cu Pu
Logs Fu Lu Succ(proj1(proj1 Ic))Gu0 Bad)as(hp & Hhp & Missing).
apply Missing.
refine(YgVz u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu
Logs Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h & _ & _ & _ & Ptr & Al & Max & _).
unfold Yo in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as <-.
exact(Yc6j u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
Qed.

Import Qb3y QatP QOg Qa5v Qac.

Lemma Yijm(start head mid u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:
let lo:=w2n packet+96 in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 mid parent previous) ->
Yckc head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(Yyw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
return_view v parent previous ->~Yfj v bs pl rows n bo arr tx log buf address msg fence first lo ->
~(storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb /\
packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok View Lost(Layout & Live).
apply(Yijk start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok View Lost).
split;[exact(YcCK start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout)|].
destruct Ready as(_ & Ix & _ & _ & _ & _ & _ & Res & _).
assert(Unique:forall e,YD u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold YD in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After Live).
Qed.
End QdB3.

Module Qcvy.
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
Import QaA QcH QaFi QcJC QalQ Qf3 Qb9 Qas QatP QoU Qap QaD Qj8 QQ Qac Qi8 QmP QaR QN Qaq Qad.
Open Scope N_scope.
Import alignment.

Local Opaque evaluate Yi.

 
Section Rollback.
Context {F:Type}(p:state 64 F)(parent bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).

Let Alloc:=YcJ p parent.
Definition Yb9B(x:state 64 F):Prop:=
packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo /\
(forall b len,Alloc b len ->exists owns,YZ x bs tx msg fence first owns /\owns b len) /\
(forall b len,Alloc b len ->forall a,YA b len a ->memory x a=memory p a) /\
exists ws item,YaA p ws item /\YaA x ws item.

Lemma YeYd(x y:state 64 F)child:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG child ->YLC x y child ->Yb9B x ->Yb9B y.
Proof.
intros Before After Fr R(Live & Own & Keep & ws & item & Seed & hp & H & A & Cap & Low & Ready).
pose proof R as(G & D & B & _).
pose proof(Y6p _ _ _ Fr R)as W.
split;[exact(YdKE p x y parent child bs pl rows n bo arr tx log address builder msg fence first lo Before After Fr R Live)|].
split.
- intros b len Seg;destruct(Own b len Seg)as(o & Rt & O).
exists o;split;[|exact O].
exact(Yiz x y bs tx msg fence first o Rt D B ltac:(intros;now rewrite G)W).
- split.
+ intros b len Seg a C;rewrite <- (Keep b len Seg a C).
destruct(Own b len Seg)as(o & (h & os & fs & warm & _ & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds) & O).
destruct(Bounds b len O)as(_ & _ & Fit).
change(w2n h<=scratchStart)in Lim;apply W;unfold YA in C;lia.
+ exists ws,item;split;[exact Seed|exists hp;split;[unfold Yo;now rewrite G|]].
refine(conj A(conj Cap(conj Low _))).
refine(Yh4 x y hp hp ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a Seg C;apply W.
pose proof(Ykw x hp ws item Low Ready b len Seg)as(_ & _ & Fit).
change(w2n hp<=scratchStart)in Cap;unfold YA in C;lia.
Qed.

Lemma YgUK(x y e w:state 64 F):
mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yl e=Yl x ->witer Qj8.journal_guard Qj8.journal_body e w ->
Yl y=Yl w ->YHF x y log ->Yb1 x y bs tx msg fence first ->
(exists ws item,YaA x ws item /\YaA y ws item) ->
Yb9B x ->Yb9B y.
Proof.
intros M Tx Ord Low Before After E W T Pass Pres(z & q & Old & New) (Live & Own & Keep & ws & item & Seed & At).
assert(Reg:YR bs pl rows n bo arr tx log builder fence first log YH)
by(left;left;right;right;right;left;right;split;reflexivity).
destruct(Yc0Y p x y e w parent bs pl rows n bo arr tx log address builder msg fence first lo
M Tx Ord Low Reg Before After E W T Pass Own Live)as(Post & Same).
split;[exact Post|split].
- intros b len Seg;destruct(Own b len Seg)as(o & Rt & O).
exists o;exact(conj(Pres o Rt)O).
- split;[intros b len Seg a C;exact(eq_trans(Same b len Seg a C)(Keep b len Seg a C))|].
destruct(live_cache_unique x ws item z q At Old)as(-> & ->).
exists ws,item;exact(conj Seed New).
Qed.
End Rollback.
End Qcvy.

Module QcKd.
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
Import Q2r Qckj Qada Q6g Qcvy QTz Qvg Qas QatP QaE QaD Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Parent.
Context {F:Type}(start before s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb child rec parent prev message:word 64)(rest:list(word 64*word 64)).
Let builder:=BuilderKeyBuffer buf.
Let Packet:=fun y:state 64 F=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Let Saved:=Yb9B s parent bs pl rows n bo arr tx log address builder msg fence first lo.
Hypothesis Parked:YBl bs pl rows n bo arr tx log buf msg fence first s.
Hypothesis Target:Yq9 before s child rec parent prev(n2w 2)message rest.

Lemma YgX9(en:state 64 F):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Packet s ->Yl en=Yl s ->Saved en.
Proof.
intros Before After(ws & item & L & _ & _ & _ & _ & (Cache & _) & _)Live Frame.
pose proof Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & StackSaved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
pose proof Target as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
refine(YeYd s parent bs pl rows n bo arr tx log address builder msg fence first lo s en child Before After Fc _ _).
- refine(conj(f_equal(@globals _ _)Frame)(conj(f_equal(@memaddrs _ _)Frame)(conj(f_equal(@be _ _)Frame)_))).
intros a _;now rewrite(f_equal(@memory _ _)Frame:memory en=memory s).
- split;[exact Live|split].
+ intros b len[Rel|(l & cap & Slot & Data & Cap & Small & Heap & ->)].
* destruct Chain as(owns & Rt & Seg);exists owns;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Rel))).
* exact(proj2(Rlog l b cap Slot Data Cap Small Heap)).
+ split;[intros;reflexivity|exists ws,item;auto].
Qed.

Lemma YgX5(mid:state 64 F):
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory s a) ->
Saved mid ->Packet mid.
Proof.
intros High((prior & Rm & Fl & Apart) & _).
pose proof Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & StackSaved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
pose proof Target as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Stack0);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
exists prior;split;[exact Rm|split;[exact Fl|]].
intros hp r0 H Ready Reg b len c k Alloc Seg.
refine(Apart hp r0 H Ready Reg b len c k _ Seg).
refine(YenV s mid parent prev Fr Pk _ b len Alloc).
intros a Hi;apply High;[lia|apply YJ6;[exact Fc|right;lia]].
Qed.
End Parent.
End QcKd.

Module QcKe.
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
Import QaFi Qc37 QaHy QblE Qcvd Qab5 Qae7 Q2r Qr2 Qtj Qcvy Qvg Qas QY QT QU QOw Q7q QAU QTF Qjq Qcz Qap QaE Qoj QaD QQ QJ Qac QaS QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YgG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).

Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.

Variable p:state 64 F.
Variable parent:word 64.
Let Saved:=Yb9B p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96).
Let Grow:=fun(x y:state 64 F)=>forall low,YaG low(globals x) ->YaG low(globals y).

Theorem YhXG(s en z h last t:state 64 F)child err empty:
mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
Yl en=Yl s ->
evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->
Yl h=Yl z ->Ya h(strlit "err")err ->
evaluate(Yact,h)=(None,last) ->Yl t=Yl last ->
Layout s ->Saved s ->Layout t /\Saved t /\Grow s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End LayoutS SavedS.
destruct(Yamm s en z h child err M Act Pre Run Caught)as(NZ & Fee).
pose proof(YbNC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Yb8p head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YP _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YKe _ _ _ _ Handler)as(u & Restore & Tail).
destruct(Yarn h u Mh Restore)as(e & w & E & W & T).
destruct(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu & Pres) & High & Replay & Records & Pass).
pose proof(YP _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YD u child)by(unfold YD;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ylc _ YXw eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YaoG u last child err empty Mu Fr Au Erru Eu Tail)as(G0 & Flag & Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
assert(Change:YLC u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D)
(conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
pose proof(YgPE bs pl rows n bo arr tx log buf msg fence first packet address start kb s h child Before After Fr Fee LayoutS)as LayoutH.
destruct(YfKR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
start h u kb YXw Mh Gh Lh Fit Before After Low Ord(or_introl eq_refl)Restore LayoutH)as(LayoutU & ws & item & Old & New & _).
split;[exact(YgPE bs pl rows n bo arr tx log buf msg fence first packet address start kb u t child Before After Fr Change LayoutU)|].
split.
- refine(YeYd p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)
u t child Before After Fr Change _).
refine(YgUK p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)
h u e w Mh ltac:(lia)Ord Low Before After E W T Pass Pres(ex_intro _ ws(ex_intro _ item(conj Old New)))_).
exact(YeYd p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)
s h child Before After Fr Fee SavedS).
- unfold Grow;rewrite(proj1 Change),<-Keys;exact(proj2(proj2(proj2 High))).
Qed.

Theorem YfOi(s en mid:state 64 F)child message empty:
code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YG child ->YD en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->
reached finish_body s Yco en ->Ya en(strlit "kind")(n2w 2) ->
Ya en(strlit "child")child ->Ya en(strlit "msg")message ->
evaluate(Yco,en)=(None,mid) ->
Layout en ->Saved en ->returned_deposit s en mid child message \/ (Layout mid /\Saved mid /\Grow en mid).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La Initial.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right.
destruct(YfKR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
start en mid kb Yco Me Ge Le Fit Before After Low Ord
(or_intror(conj eq_refl(ex_intro _ child(conj K(conj Ch Fail)))))Pre La)as(Post & ws & item & Old & New & _).
destruct(YaNQ en mid child Me K Ch Fail Pre)as(e & w & E0 & W & T).
destruct(YaUs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as((_ & Pres) & High & _ & _ & Pass).
split;[exact Post|split;[|exact(proj2(proj2(proj2 High)))]].
exact(YgUK p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)
en mid e w Me ltac:(lia)Ord Low Before After E0 W T Pass Pres(ex_intro _ ws(ex_intro _ item(conj Old New)))Initial). }
destruct(YaqP _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d & done & Site & C & M & Same & [(rv & Run & End)|(err & h & last & Run & _ & Err & H & Handler & End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhXG en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La Initial).
Qed.
End Handler.
End QcKe.

Module QcKf.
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
Import QcH QaKh QbOT QbPe Q2r Qf3 Q1H Qtj Qada Qafz Q45 Q6g Qpa QcuW Qbnx QcuX QbTB Qa4s Qcvy QabQ Q8i QadU QTz Qvg Qa5v QaRc Qb3y QbM Qas QY QU QatP QZ QaE QbQ Qm4 QaD Qpb QQ QKc QOg Qqk Qcf Qac QaS Qni QaR QN QdO Qet.
Import QctM.
Import Qb3j.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YfXe(start before s mid x v:S)o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->
YjD before s ->Yw0 before msg ->
(exists ws item,YaA before ws item /\YaA s ws item) ->
mapped s ->mapped mid ->G mid ->Yqj s mid bs tx msg ->YaDA s mid child ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
(forall a,w2n rec<=w2n a ->Y8p child a ->memory mid a=memory s a) ->
Yb9B s parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)mid ->
(forall low,YaG low(globals s) ->YaG low(globals mid)) ->
Yl x=Yl(Ye2 mid parent prev) ->
YHj s x parent prev bs tx msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->
mapped x ->Ya x(strlit "child")child ->
evaluate(Yji,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
(w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb /\G v) /\
(return_view v parent prev ->Yfj v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Proof.
intros G builder Bx Prot Suspend(ws & item & Old & New)M Mid Gm Replay Safe
Parked Return High(_ & _ & LowCells & w & q & Now & Post)Grow X Ix0 Before After Layout Live Mx Name Arm Flow.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(YaLo start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
Bx(proj1 Return)Prot eq_refl(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
destruct Parked as(Joint & ev & r & p & pr & tag & m & Stack & Link & Above & Saved & Fr & Low & Gap & Parent & Buf & SO & Chain & Pk & Logs & FloorL & Rlog).
destruct Return as(_ & _ & _ & Fc & Rlo & Rhi & Ahead & Fp & Top & A & R & EnLink).
pose proof Stack as(Ev0 & Cur0 & (ew & Empty) & Pl);unfold YD in Ev0,A;rewrite A in Ev0;injection Ev0 as <-.
rewrite R in Cur0;injection Cur0 as <-.
destruct Link as(P0 & P8 & _).
pose proof EnLink as(L0 & L8 & _).
rewrite L0 in P0;injection P0 as <-;rewrite L8 in P8;injection P8 as <-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)
by(intros a H L;exact(High a ltac:(lia)(YJ6 child a Fc(or_intror L)))).

pose proof Safe as(Keep & Keys).
assert(St:Ya0 mid child rec).
{ split;[unfold YD;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YaJW s mid child child Safe Fc(or_introl eq_refl)Pl). }

destruct(Replay
(YPm s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads & Cells).
assert(Jm:Yez bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Ypw mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Y8L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables
(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-.
exact(Y6o s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y6o s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;
destruct Fr as(H & EndP & _);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YSJ mid parent).
{ apply(Yapr s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YOp mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yd0 x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yjw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YkO x parent prev).
{ apply(Yyu s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yae true::Yie) ->
FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X : globals x=globals(Ye2 mid parent prev)).
unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yie,Ylu in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(GrowX:forall low,YaG low(globals s) ->YaG low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h & H & B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ybdm s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX
(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog
ltac:(intros a H;rewrite MemX;apply Hi;lia)
ltac:(intros b len Rel a C W;rewrite MemX;exact(LowCells b len(or_introl Rel)a C)))
as(Cx & Px & Lx).
destruct(YfLh before s mid x child rec parent prev message rest msg Target Suspend Prot High X
(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0)Px)as(Clear & Capacity).
assert(BufferX:Yab x parent).
{ apply(Yio mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Ye2 mid parent prev));unfold Ye2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Ya4a mid x v child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX Rx Zero View Arm Flow)as(a & c & Roll & Account & Tail & Mc & Bc & Ic & FC).
pose proof(YcCK start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x parent prev X Layout)as Lu.
assert(Gu0:Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ assert(Unique:forall e,YD x e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as Active;unfold YD in E,Active;rewrite Active in E;now injection E. }
split;[|split;[intros ev E;rewrite(Unique ev E);exact Clear|exact Capacity]].
split;intros ev E;rewrite(Unique ev E);[exact Lx|].
exact(switch_packet_live mid x parent prev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)X Before After Live). }
destruct(YfXi start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After
mid x a c child parent Jm(proj1 St)Mx Name Fr(proj1(proj1 Ic))View Lu Roll Account)as(La & Lc).
split.
- intros PlF BoF;split.
2:{ assert(Gx:G x).
{ eapply YuC;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
exact(YftM head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX(or_introl Zero)View PlF BoF(or_introl Zero)Gx Arm Flow). }
exact(Yfa5 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After
c v Yy8 parent prev o(or_introl eq_refl)Mc Fr Ic FC Lc Tail Flow).
- intro ViewEnd.
pose proof(YfXk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After
mid x a c child parent prev Jm(proj1 St)Mx Name Fr Low Gap Pm Ix BufferX Zero Px View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws1 & item1 & L & _ & _ & _ & _ & (Cache & _) & _).
exact(Ye0Z c v Yy8 parent prev o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)
Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws1(ex_intro _ item1 Cache))Ok).
Qed.
End QcKf.

Module QdB4.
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
Import HostMemory.
Import asm.
Import extra.
Import Qpf QGw Q2r Qr2 QcH3 Qtj Qada QeD Qb9 Qpa QabQ QTz Qa9K QaAp QdA QY QT QU Qcz Qow Qan QZ QaE QaD QQ QOg Qa6 Qai QJ Qac QbA QN QG QdZ Qae.
Import Qjq.
Import Qc35 Qb4g Qa4s QaIM Q1H Qqk QTm Qab.
Import QcH Qh0 Q8L QjB Qas.
Import Qc37 Qvg Q8y Qa4p.
Import QbPe QaKh QaRc QaS.
Import QdB3 QatP.
Import Qcki Qckj Qp7.
Import QcKd QcKe QcKf Q6g Qae7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yk42 start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->
YjD before en ->Yw0 before msg ->
(exists ws item,YaA before ws item /\YaA en ws item) ->
YBl bs pl rows n bo arr tx log buf msg fence first en ->
Yq9 before en child rec parent prev(n2w 2)message rest ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->
mapped en ->(forall u last,reached finish_body en YdO u ->Ya u(strlit "child")child ->
Ya u(strlit "kind")(n2w 2) ->evaluate(YdO,u)=(Some result,last) ->
Yl last=Yl z ->YHj en u parent prev bs tx msg fence first ->
YekN bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev) ->
(forall sn mid,Yl sn=Yl en ->evaluate(Yco,sn)=(None,mid) ->
returned_deposit en sn mid child message ->Yj mid child 160=panSem.Word(n2w 0) /\
(forall low,YaG low(globals en) ->YaG low(globals mid)) /\
((exists L,Ybs en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L /\
~Ybs mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->
False) /\
(exists ws item,YaA en ws item /\Yb7 mid ws bs /\YjX pl bs msg item /\
YbB mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->
YdpQ head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->
False.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M Arm Cache(sn & mid & u & last & Site & Frame & K & Ch & Ms & Pre &
Gm & Mm & Records & Replay & High & Keys & Choice & At & Child & Kind & Msg &
Shift & Dispatch & End & Mark & Mem & Saved).
destruct(Arm u last At Child Kind Dispatch End Saved)as
(p & x & v & o & Eq & Name & Which & Seen & Run & Flow & Lost & View).
assert(Cell:Yj u child 160=Yj mid child 160).
{ unfold Yj;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z & Ret & Rest)],Which as[(F' & P)|(Z' & P)];try contradiction.
- subst p.
pose proof Parked as(_ & ev & r & par & pr & tag & m & (_ & _ & (empty & Empty) & _) & _).
pose proof Target as(_ & _ & _ & Fr & _ & _ & _ & _ & _ & Act & _).
assert(Me:mapped sn)by(change(mapped(Yl sn));rewrite Frame;exact M).
assert(Ae:YD sn child)by(change(YD(Yl sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))
by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
pose proof(YgX9 start before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest
Parked Target sn Before After Layout ParentLive Frame)as Seed.
destruct(YfOi head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
start kb en parent en sn mid child message empty(proj1 M)Me
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre
(YiR start en sn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Layout)Seed)
as[Returned|(Post & State & Grow)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(Yck6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en sn mid child message empty(proj1 M)Me
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_ & Protect & _)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
apply Lost.
refine(proj2(YfXe start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches M Mm Gm Replay(Ybjz en sn mid child Frame Protect)Parked Target High State _
(eq_trans Eq Shift)(YahC en u x parent prev bs tx msg fence first Eq Saved)Before After Post _
(path_mapped _ _ _ _ M Seen)Name Run Flow)View).
+ intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+ exact(YgX5 before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)child rec parent prev message rest
Parked Target mid High State).
- exfalso;destruct(Cache sn mid Frame Pre Ret)as(_ & Grow & Reduce & Prefix).
destruct Rest as(Live & Setter & Words).
pose proof Prefix as(ws & item & Old & _ & _ & New).
pose proof(YelR start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow
(eq_trans Eq Shift)(YahC en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_ & _ & _ & _ & Bottom & Room & Ahead & Fr & Gap & _).
subst p.
pose proof(Yijm start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo(eq_trans Eq Shift)Ready Run Flow View Lost)as Damage.
apply Reduce.
exact(YfOm start before en mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
Qed.
End QdB4.

Module Qcvz.

Import Qcs Qdj.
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
Import HostMemory.
Import asm.
Import extra.
Import Qpf QcH QJf QjB Qcux QcJG QcaQ Qae7 Qh0 Qr2 QvN Qtj Qada Qafz QeD Qpa QTz Qa9K Q9Y Q8L Qvg Qas QY QT Qah Qjq Qcz Qan QaE QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qmd QdZ.
Import QaS.
Import Qcki Qp7.
Import QcJH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ye1q kb input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
Ycx bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->
YtW s child rec ->
YBl bs pl rows n bo arr tx log buf msg fence first s ->
Yq9 before s child rec parent prev(n2w 2)message rest ->
Yl en=Yl s ->evaluate(Yco,en)=(None,mid) ->
G s ->Live s ->returned_deposit s en mid child message ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
Yj mid child 160=panSem.Word(n2w 0) /\
(forall low,YaG low(globals s) ->YaG low(globals mid)) /\
((exists L,Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L /\
~Ybs mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->
False) /\
exists ws item,YaA s ws item /\Yb7 mid ws bs /\YjX pl bs msg item /\
YbB mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg
(_ & _ & sp & _ & _ & Sp & Low & _)
(J & ev & r & p & pr & kind & m & Stack & _)
(_ & _ & _ & Fc & Rlo & Rhi & Above & Fp & Top & A & Cur & Link)
Frame Pre Gs Ls Ret Layout.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
destruct Layout as(ws & item & L & Work & PW & Placed & Location & Prefix & _).
pose proof(proj1 Prefix)as(hp & _ & _ & _ & LowWs & _ & (_ & Slot) & _ & Earlier & _).
pose proof Placed as(l & h & _ & tab & _ & _ & _ & _ & Id & TabEnd & _).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(BaseWs:88<=w2n ws)by(unfold sourceBase in LowWs;lia).
assert(Prior:w2n pl<=w2n ws)by lia.
assert(FitWs:w2n ws+40<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev & Rc0 & _);unfold YD in Ev,A;rewrite A in Ev;injection Ev as <-.
rewrite Cur in Rc0;injection Rc0 as <-.
pose proof(YPm s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YAu s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_ & _ & (e & rr & _ & _ & (E & _) & B)).
unfold YD in E;rewrite A in E;injection E as <-;exact B.
- destruct J as(_ & (e & rr & a & b & _ & _ & _ & (E & _) & _ & _ & Links) & _).
unfold YD in E;rewrite A in E;injection E as <-;exact Links. }
pose proof(Yayq s en child rec bs tx msg Fc(YKg s en(Ymc s en Frame))
(Yx8 s en bs tx msg Frame)Child)as Ce.
assert(Loce:Ycx bs tx msg fence first en child)by exact(YfS bs tx msg fence first s en child Frame Loc).
destruct(Ydrs input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)
as(Kept & Dm & Grow & Gm & Lm & Cm & Zero & Pres & Records & Replay & High & Keys).
pose proof(YfOb ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message
D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi Ret)as Band.
pose proof(YcD s en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame Prefix)as Pe.
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & _ & Byte & _).
destruct(YiqJ en mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Pe(YnS s en ws bs Frame Placed)Location Band Kept Pres Grow
(Yao _ _(proj1 decoder_keeps_ws) (Yco,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Pre)
Dm Byte)as(New & C).
split;[exact Zero|].
split;[intros low Bound;apply Grow;rewrite Gl;exact Bound|].
split.
{ intro Loss.
apply(YgrN input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec
D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(YfOn input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp
D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce
ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret Frame Loss). }
exists ws,item;exact(conj(proj1 Prefix)(conj New(conj Location C))).
Qed.
End Qcvz.

Module Qc38.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QcH QaVm QaG0 QaVl QbpR Qug QbpA Q5W Qpx QWp QblF Qbgj QbPd QbKo Qbgk QbX7 QbrL Q4v QbDg QKJ Q8M QaIP Q8N Qave Qcbn QUK Qvg Q8y QbjT QaRc QbYz QaIQ QaMZ QdA Qas QY QT Qb8 Qan QaK Qa1 Qbg Qcc QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qkv Qai QoB QJ Qac Qag QkZ QTj Qaa QN QG Qaz Qj3 Qeu Qaw.
Open Scope N_scope.

Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).

Definition YgJU(s:S):Prop:=
forall d op h pre r,
reached YU s Yz d ->Yl d=Yl s ->
(op=244 \/op=250) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(YdN(Yh(Yaz op)),h)=(r,pre) ->
YaU r ->
YaxK bs tx msg fence first pre /\
(forall t,Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->
Yw0 t msg) /\
forall en mid rp p,Yx pre=Yx en ->reached(Yh(Yaz op))h Ybm en ->
Y7 en ->YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
YwV mid rp p ->Yadm s mid pl bs p ->
False.

Lemma Yktl input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
log_ready x bs tx msg fence first ->
Yw0 x msg ->YgJU(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old Logs Clear
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys(dec_clock x)d op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YaYW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YaYX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YaYx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick
(ex_intro _ aa(ex_intro _ ak Linked))h(Yaz op)pre r _ eq_refl
(Yn _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Ya7H(dec_clock x)bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h(Yaz op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>Yb8j input ctxt s0 k sys lower h(Yaz op)
site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(YeVi(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre(Yaz op)r ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))
as((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep).
pose proof(Y6D(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YTN(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(Y6n(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y0f _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
+ intros t Eq Dom Byte.
refine(YeSw start(dec_clock x)pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
(Ycy5 start x _ _ _ _ _(proj1 Sep0)) (proj1(proj2(proj2 Old)))_ LayoutTick(proj1 Xs)Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par(YaCx(dec_clock x)x rp par eq_refl E)Bad).
+ intros en mid rp p Data R Aen Args Call Edge Damage.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
assert(L:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 Xs))))). }
pose proof(YaYF en mid ev rec(proj1 Men)Aen Fr Gap St L Args Call)as Push.
assert(Cs:YaK(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(C:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(eq_sym(f_equal fst Data))
(Y4I(dec_clock x)pre ev rec tail root stack Cs Nest Up)))). }
pose proof(YaTW en mid ev rec tail root stack C Nest Men Aen Fr Gap St L Push)as Entry.
destruct(Ydm2 input ctxt s0 k en mid ev rec tail root stack D Here Fr Gap L Entry)
as(child & next & cm & Now & _ & Step & _).
assert(Lift:YzL(dec_clock x)en ev rec).
{ unfold YzL,YoX,record_words,Yj.
rewrite <-(f_equal fst Data:memory pre=memory en);exact Up. }
destruct(YgI6(dec_clock x)mid ev rec tail root stack child next rp p pl bs
Cs Nest(proj1(proj2(proj1(proj2 Xs))))Now(YbaM _ _ _ _ _ Lift Step)Edge Damage)
as[Cache|(_ & -> & Del)].
2:{ exact(Yg5K(dec_clock x)pre en mid ev rec tail root stack l hp
bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok Data(Yb7y input ctxt s0 k en mid ev rec D Here Men Aen Fr Gap St Args Call)Del). }
destruct LayoutTick as(ws & item & labels & (Front & _) & _ & _ & _ & Prefix & _).
pose proof(proj1(proj2(proj2 Ok)ws item kb Prefix))as PreCache.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Hit))as Mh.
pose proof(Yqb pre en ws item PreCache(eq_sym Data)
(eq_trans(proj2 Men)(eq_trans(eq_sym(proj2 Mh))(eq_sym Dom)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym Byte)))as EnCache.
exact(YkmL input ctxt s0 k op h en mid ev rec tail root stack ws item(dec_clock x)pl bs
D(Yn _ _ _ _ _ _ Sys Hit)Op R Entry Front(proj1 Prefix)EnCache Cache).
Qed.
End Setup.
End Qc38.

Module Qc39.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig QbzF QaXW QciN Qpx QctN QbDg Qbcd Qbnw Qave QbjT QcaY QT Qah QaK Qbg QaE Qgx QCD Q4k QaM QQ QjR Qbp Qab QoB QJ Qac Qag QkZ QN Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition Ybid(s:S)r p msg:= YwV s r p /\ YH6 s p msg.

Lemma YknW(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo r p:
mapped h ->(op=244 \/op=250) ->
evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) ->
Yl y=Yl t ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
Ybid y r p msg ->
(forall pre,evaluate(YdN(Yh(Yaz op)),h)=(None,pre) ->
YaxK bs tx msg fence first pre) ->
exists pre en mid flag,evaluate(YdN(Yh(Yaz op)),h)=(None,pre) /\
Yx pre=Yx en /\reached(Yh(Yaz op))h Ybm en /\
evaluate(Ybm,en)=(Some(panSem.Return flag),mid) /\ YlW en /\
(Ybid en r p msg \/ (flag=ValWord(n2w 1) /\Yl t=Yl mid /\ Ybid mid r p msg)).
Proof.
intros M Op Run Exit Post(Edge & Loss)Setup.
set(body:=Yh(Yaz op))in *.
assert(Args:fst(Yj9 body)=fst(Yj9(YnY op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 body))QCD.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YdmJ op body h t value eq_refl Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & R & Call & Recipient & Qg & One & Fp & Mp & Tail & End).

exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Qg _))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(YcxH bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].

- right;refine(conj H(conj(One H)_)).
pose proof(eq_trans Exit(One H))as F.
split;[exact(YaCx y mid r p(eq_sym F)Edge)|].
change(YH6(Yl mid)p msg);rewrite <-F;exact Loss.
- left;destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & (empty & Empty) & _).
pose proof(YaoH en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
refine(Ycci start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p
Post A C(YeYp ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))_ Edge Loss).
rewrite(f_equal globals Exit:globals y=globals t),(f_equal globals End:globals t=globals fin).
transitivity(FLOOKUP(globals post)(strlit "ws")).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (QCD.after_started,post)(proj1 Mp)eq_refl _ _ Tail).
+ rewrite(f_equal globals Fp:globals post=globals mid).
exact(Yao _ _(proj1 ws_pointer_after_init) (Ybm,en)(proj1 Me)eq_refl _ _ Call).
Qed.

Lemma Ykou(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo r p:
mapped h ->(op=244 \/op=250) ->
evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) ->
(forall en,reached(Yh(Yaz op))h Ybm en ->Y7 en) ->
Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->
evaluate(Yve,z)=(None,u) ->Yl y=Yl u ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->

Ybid y r p msg ->
(forall pre,evaluate(YdN(Yh(Yaz op)),h)=(None,pre) ->
YaxK bs tx msg fence first pre) ->
(evaluate(YdN(Yh(Yaz op)),h)=(Some(Exception(strlit "EvmErr")exn),t) /\ Ybid t r p msg) \/
exists pre en mid,evaluate(YdN(Yh(Yaz op)),h)=(None,pre) /\
Yx pre=Yx en /\reached(Yh(Yaz op))h Ybm en /\
YlW en /\evaluate(Ybm,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\
Yl t=Yl mid /\ Ybid en r p msg.
Proof.
intros M Op Run Arena Z Err Catch Fin Post(Edge & Loss)Setup.
pose proof(YP _ _ _ _ Run M)as Mt.
set(body:=Yh(Yaz op))in *.
assert(Args:fst(Yj9 body)=fst(Yj9(YnY op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target Yhe[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9 body))QCD.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(Yacn op body h t exn Op Args Cut M Run)as[Early|(pre & en & mid & Pre & Data & R & Qg & Call & End)].

- left;split;[exact Early|].
destruct(YaMQ start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(ev & rec & A & C & W).
refine(Ycci start t y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p
Post A C W _ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact Mt).
exact(Yao _ _(proj1 ws_pointer_after_init) (Yve,z)(proj1 Mz)eq_refl _ _ Catch).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
pose proof(YcxH bs tx msg fence first pre en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old & ev & rec & Fr & Gap & Live).
pose proof(proj1 Live)as(A & C & _).
pose proof(Yc4Y ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YIL ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YaMQ start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Post)as(e & rt & Et & Ct & Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev & Cur & _).
unfold YD in Et,Ev;rewrite Ev in Et;injection Et as <-;rewrite Cur in Ct;injection Ct as <-.

refine(Ycci start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p
Post A C(YvY ev rec _ _ _ W(YvY ev rec _ _ _ Wt Wy))_ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact Mt).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yve,z)(proj1 Mz)eq_refl _ _ Catch).
+ rewrite(f_equal globals Z:globals z=globals t),(f_equal globals End:globals t=globals mid).
exact(Yao _ _(proj1 ws_pointer_after_init) (Ybm,en)(proj1 Me)eq_refl _ _ Call).
Qed.
End Qc39.

Module QdB5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbpR Qa4n Qpx Qc39 Qc38 QbDg Qbnw Qave QbjT QaQy QaRc QT Qa1 Qbg Qgx QQ Qbp Qab QJ Qac Qag QkZ Qaa QN Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YknS(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo rp p:
mapped(dec_clock s) ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached YU(dec_clock s)Ybm en ->Y7 en) ->
YgJU bs pl tx msg fence first(dec_clock s) ->
Ybid y rp p msg ->Yxq(dec_clock s)y(fun op h t r=>YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm s t pl bs p) ->
Yxq(dec_clock s)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)).
Proof.
intros M Post Arena Setup Damage
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Park & Lost0 & W & Ws & Changes) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj(conj Park(conj Lost0(conj W(conj Ws Changes))))_)End))))))))).
enough(Exclude:~(w2n b=244 \/w2n b=250))by(clear - Kind Exclude;lia).
intro Op.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite E;exact M).
pose proof(fun pre r=>Setup _(w2n b)h pre r Site eq_refl Op Path E)as Step.
assert(Ready:forall pre,evaluate(YdN(Yh(Yaz(w2n b))),h)=(None,pre) ->
YaxK bs tx msg fence first pre).
{ intros pre Pre;exact(proj1(Step pre None Pre Logic.I)). }
assert(Clear:forall pre en,evaluate(YdN(Yh(Yaz(w2n b))),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh(Yaz(w2n b)))h Ybm en ->
Yw0 en msg).
{ intros pre en Pre Data R.
pose proof(path_mapped _ _ _ _ Mh R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D & _ & B & _).
exact(proj1(proj2(Step pre None Pre Logic.I))en Data
(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 Mh))(eq_sym D)))
(eq_trans(Qbg.reached_byte_order _ _ _ _ R)(eq_sym B))). }
destruct End as[(v & Ret & Fin)|(exn & z & u & Ret & Z & Err & Catch & Fin)].
- destruct(YknW start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo rp p
Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret))Fin Post Damage Ready)
as(pre & en & mid & flag & Pre & Data & R & Call & Args & Loss).
pose proof(Clear pre en Pre Data R)as Good.
destruct Loss as[(Edge & Lost)|(-> & Exit & Bad)];[exact(False_rect _(Good rp p Edge Lost))|].
refine(proj2(proj2(Step pre None Pre Logic.I))en mid rp p Data R
(Arena en(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R)))Args Call(proj1 Bad)_).
change(Yadm(dec_clock s) (Yl mid)pl bs p);rewrite <-Exit.
destruct Changes as[Cache|[Pkt|(No & Old)]].
+ left;exact Cache.
+ right;left;exact Pkt.
+ right;right;split;[exact No|].
intros rp1 Parked;exact(Old rp1(YaCx(dec_clock s)s rp1 p eq_refl Parked)).
- destruct(Ykou start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo rp p
Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret))
(fun en R=>Arena en(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R)))Z Err Catch Fin Post Damage Ready)
as[(Early & Edge & Lost)|(pre & en & mid & Pre & Data & R & _ & _ & _ & Edge & Lost)].
+ exact(proj1(proj2(Step t _ Early eq_refl))t eq_refl eq_refl eq_refl rp p Edge Lost).
+ exact(Clear pre en Pre Data R rp p Edge Lost).
Qed.
End QdB5.

Module Qc4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbwM Qpx Qbrz QWp QarQ QSD QbpC Q4v Qci0 QbDg QblJ QaIP Q8N Qvg Q8y QbjT QaRc QbYz QaMZ QdA Qas Qxq QY QT Qan QaK Qa1 Qbu QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qai QJ Qac Qag QTj Qaa QN QG Qaz Qeu Qaw.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.

Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YgAh(s:S):Prop:=
forall d op h pre r,
reached YU s Yz d ->Yl d=Yl s ->
(op=241 \/op=242) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(before_mark YbU(Yh(Yaz op)),h)=(r,pre) ->
YaU r ->
YaxK bs tx msg fence first pre /\
forall t,Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->
Yw0 t msg.

Lemma Yktb input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
Yw0 x msg ->YgAh(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old Clear
d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjB bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaQK(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YaJX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaI4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YaJY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
destruct(YdPG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow
Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)
as(((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep) & Sender & Watch).
pose proof(Y6D(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YTN(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(Y6n(dec_clock x)pre ev rec tail root stack bs tx msg fence first
(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_
(Y0f _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i & Small & ->)|Above] & Ne);[|exact(High q Above)].
apply Keep;lia.
- intros t Eq Dom Byte.
refine(YeSw start(dec_clock x)pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
(Ycy5 start x _ _ _ _ _(proj1 Sep0)) (proj1(proj2(proj2 Old)))_ LayoutTick(proj1 Xs)Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par(YaCx(dec_clock x)x rp par eq_refl E)Bad).
Qed.
End Setup.
End Qc4a.

Module Qc4b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig QbpD QbzF QbpR Qa4n QaXW Qpx Qc4a QcHA Qc39 QbDg Qbnw Qave QaQy QaRc QcaY Qxq QT Qah QaK Qa1 Qbg Qbu QaE Qgx QLv QFp QQu Qbr QaM QQ Qbp Qab QJ Qac Qag Qaa QN Qj3 Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YdKS(f:decl 64) (h t:S) (r:option(result 64))msg:Prop:=
exists pre u target ev,
evaluate(before_mark YbU(Yh f),h)=(None,pre) /\
caller_path YbU target u(Yh f)h /\Yx pre=Yx u /\
Yw0 u msg /\YbLF f h u t ev r.

Lemma Yj4e(start h t y:S)f r bs pl rows n bo arr tx log buf address msg fence first lo rp p:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->
evaluate(Yh f,h)=(r,t) ->
((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/
(exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some ex /\evaluate(Yve,z)=(None,v) /\Yl y=Yl v)) ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached(Yh f)h Ybm en ->Y7 en) ->

(forall pre rr,evaluate(before_mark YbU(Yh f),h)=(rr,pre) ->YaU rr ->
YaxK bs tx msg fence first pre /\
forall u,Yx pre=Yx u ->memaddrs u=memaddrs pre ->be u=be pre ->
Yw0 u msg) ->
Ybid t rp p msg ->Ybid y rp p msg ->YdKS f h t r msg.
Proof.
intros Kind M Run End Post Arena Setup(Et & Lt) (Ey & Ly).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct(Yard h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Exec & Data & Path & At & Bind & Exit & _)].

{ destruct(Setup t _ Early eq_refl)as(_ & Clear).
exact(False_rect _(Clear t eq_refl eq_refl eq_refl rp p Et Lt)). }
destruct(Setup pre None Exec Logic.I)as(Ok & Clear).
pose proof(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YcxH bs tx msg fence first pre u Data
(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old & ev & rec & Fr & Gap & Stack).

pose proof(Clear u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B)))as Good.
exists pre,u,target,ev;refine(conj Exec(conj Path(conj Data(conj Good _)))).
assert(No:~Yvh ev rec u last).
{ intro W.
assert(Same:FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals u)(strlit "ws")).
{ exact(Yao _ _(proj1 ws_pointer_after_init) (_,u) (proj1 Mu)
(proj1(Yam _ _(proj1 ws_pointer_after_init) (Yh f)h _ u(proj1 M)
ltac:(destruct Kind as[->| ->];reflexivity)At))_ _ Bind). }
assert(Fail:Yvh ev rec u y ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->False).
{ intros Ref Key.
destruct(Ycci start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p
Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))Ref Key Ey Ly)as(E & L).
exact(Good rp p E L). }
destruct End as[(v & _ & Eq)|(ex & z & v & _ & Z & Err & Catch & Fin)].
- apply(Fail(YvY ev rec u last y W(YIL ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))).
rewrite(f_equal globals(eq_trans Eq Exit):globals y=globals last);exact Same.
- pose proof(YP _ _ _ _ Bind Mu)as Ml.
destruct(YaMQ start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo
Ml(eq_trans Z Exit)Err Catch Fin Post)as(e & rc & E & C & W2).
pose proof(proj1(proj1(proj1 W)))as(A & Cur & _).
unfold YD in E;rewrite A in E;injection E as <-;rewrite Cur in C;injection C as <-.
apply(Fail(YvY ev rec u last y W W2)).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z,Exit;exact Ml).
rewrite(f_equal globals Fin:globals y=globals v).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yve,z)(proj1 Mz)eq_refl _ _ Catch).
+ rewrite(f_equal globals(eq_trans Z Exit):globals z=globals last);exact Same. }
enough(YbLF f h u last ev r)as(en & mid & val & Eq & Reach & A & G & Gen & E & Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,call_tail_shape in At,Bind.
exact(Ycu8 _ h u last ev rec M Fr Gap Stack No YAF Yum r
(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C & Sh & Ft);rewrite C in Cut;injection Cut as <-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(Ycu8 _ h u last ev rec M Fr Gap Stack No Yyd cc_pay r
(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.

Lemma Yj4f(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo rp p:
mapped(dec_clock s) ->Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
(forall en,reached YU(dec_clock s)Ybm en ->Y7 en) ->
YgAh bs tx msg fence first(dec_clock s) ->
Ybid y rp p msg -> Yxq(dec_clock s)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)) ->
Yxq(dec_clock s)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm s t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\YdKS(Yaz op)h t r msg))).
Proof.
intros M Post Arena Setup Damage
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Old & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Old _)End))))))))).
destruct(classic(w2n b=240 \/w2n b=245))as[Yes|No];[now left|right].
assert(Op:w2n b=241 \/w2n b=242)by lia.
split;[exact Op|].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite E;exact M).
refine(Yj4e start h t y(Yaz(w2n b))r bs pl rows n bo arr tx log buf address msg fence first lo rp p
_ Mh Run End Post(fun en R=>Arena en(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path R)))
(fun pre rr Exec=>Setup _(w2n b)h pre rr Site eq_refl Op Path E Exec) (conj(proj1 Old)(proj1(proj2 Old)))Damage).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qc4b.

Module QdB6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qma QcH QaG0 QbpR Qa4n Qf3 Q5W QbwM Qpx Qbrz QWp QarQ Qc4b QSD Qb38 QbpC QbPd Qaw8 QayA Q4v QbTm Qci0 QR1 Qax5 QakG QblJ QKJ QaIP Qbnw Qave Qcbn Qvg Q8y QbjT QaQy QaIu QaIQ QaMZ Quw QdA Qas QY QT Qb8 Qan QaK Qa1 Qbg Qcc QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qai QJ QaW Qac Qag Qaa QN QG Qaz Qj3 Qeu Qaw.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.

Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Yj4L input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
forall d op h t rv rp p,
reached YU(dec_clock x)Yz d ->Yl d=Yl(dec_clock x) ->
(op=241 \/op=242) ->reached Yz d(Yh(Yaz op))h ->
Yl h=Yl(dec_clock x) ->
(forall site,reached YU(dec_clock x)Ybm site ->Y7 site) ->
YdKS(Yaz op)h t rv msg ->YwV t rp p ->Yadm x t pl bs p ->False.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0
(e0 & bankrec & t0 & b0 & st0 & Bank & _ & _ & _ & _ & Buf & _)Joint TxOrder Old
d op h t rv rp p LocalSite Frame Op LocalHit H Arenas
(pre & u & target & e & Exec & Path & Eq & _ & en & mid & value & Ret & Reach & Act & Data & Gen & Out & Addresses & _)Edge Damage.
assert(Flow:YaU(@None(result 64)))by exact Logic.I.
pose proof(Yn _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YTP start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev & rec & tail & root & stack & Live & Nest & Spill & _) & X) & CR) & Owned & _).
pose proof(proj1 Live)as(Ev & Cur & _).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l & Xs) & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by
exact(YiR start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YD x ev)in Ev;unfold YD in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix & (child & rec0 & aa & ak & Fr' & Lo & Sep' & (E' & R' & _) & Linked) & _).
assert(child=ev)by(unfold YD in E',Ev;rewrite Ev in E';now injection E').
subst child.

pose proof(proj1 Linked)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(Yfb input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YMu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):
Qkl.Yjt(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):
YjB bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YBW(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaQK(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YaJX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YaI4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YaJY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }
destruct(YdPG(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow
Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)
as(((((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Marks) & Msg & High) & _) & Keep) & Sender & Watch).
pose proof(Y6D(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as At.
pose proof(Yn _ _ _ _ _ _ Sys At)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(Arenas en(Yn _ _ _ _ _ _ LocalSite(Yn _ _ _ _ _ _ LocalHit Reach)))as Aen.
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yei pre en ev rec Same Stack)as St.
pose proof(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 Xs)))))as Log.
assert(L:Yn5 en ev rec)by(unfold Yn5,Yj;rewrite(f_equal fst Same:memory en=memory pre);exact Log).
assert(Cs:YaK(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Chain:YaK pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I(dec_clock x)pre ev rec tail root stack Cs Nest Up))). }
destruct LayoutTick as(ws & item & labels & Work & _ & _ & _ & Prefix & _ & Regions).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo labels
(proj1(proj2 Ok)labels Regions) (proj1 IxPre)OrderPre Marks)as(Tables & Journal).
pose proof(YXZ(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:Yzd en).
{ refine(Y1b _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YWw h pre u ev(Yaz op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh Path Tables Journal Input). }
pose proof(Ybw2 pre en mid ev rec tail root stack Men Aen Same Fr Gap Stack Chain Nest Log Rows Gen)as Entry.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as Clock.
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low.
destruct(YeWS input ctxt s0 k lower en mid ev rec tail root stack D U P Low Gen Here Fr Gap L Entry)
as(child & next & cm & Now & _ & Step & _).
assert(Lift:YzL(dec_clock x)en ev rec).
{ unfold YzL,YoX,record_words,Yj.
rewrite(f_equal fst Same:memory en=memory pre);exact Up. }
assert(Dmg:Yadm(dec_clock x)mid pl bs p).
{ unfold Yadm,Yaz3,Y5l,YcuG,Yj in Damage.
rewrite(f_equal memory Out:memory t=memory mid)in Damage.
destruct Damage as[(w & q & Live0 & Rest)|[Bad|[Inactive NoneParked]]].
- left;exists w,q;split;[exact(Yqb x(dec_clock x)w q Live0 eq_refl eq_refl eq_refl)|exact Rest].
- right;left;exact Bad.
- right;right;split;[exact Inactive|].
intros j E;exact(NoneParked j(YaCx(dec_clock x)x j p eq_refl E)). }
destruct(YgI6(dec_clock x)mid ev rec tail root stack child next rp p pl bs
Cs Nest(proj1(proj2(proj1(proj2 Xs))))Now(YbaM _ _ _ _ _ Lift Step)
(YaCx t mid rp p(eq_sym Out)Edge)Dmg)as[Cache|(_ & -> & Del)].
2:{ exact(Yg5K(dec_clock x)pre en mid ev rec tail root stack l hp
bs pl rows n bo arr tx log buf address msg fence first lo
Nest Xs Hp Hi Ok(eq_sym Same) (Yb5Q input ctxt s0 k lower en mid ev rec D Here Men Aen Fr Gap St Rows U P Low Gen)Del). }
pose proof(proj1(proj2(proj2 Ok)ws item kb Prefix))as PreCache.
pose proof Cache as(w & q & Other & _ & Base & Fit & _).
destruct(live_cache_unique(dec_clock x)ws item w q(proj1 Prefix)Other)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YYh h pre u en ev(Yaz op)target bs tx msg fence first
Kind Mh Fr Eh Path Eq Addresses Input)as Keys.
pose proof(Yqb pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & Floor & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
destruct(YeWR pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws sys
input ctxt s0 k lower en mid ev rec tail root stack D U P Sys At ltac:(unfold sourceBase in Floor;lia)ltac:(lia)
Work(proj1 Work)Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(_ & Band).
exact(YdiS(dec_clock x)pre mid ws item pl bs(proj1 Prefix)PreCache Band Cache).
Qed.
Lemma Yih0 y rp p input ctxt s0 k sys lower x kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys YU(dec_clock x) ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x ->
YbL start x ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
YbT x tx ->Yek bs tx msg fence first(dec_clock x) ->
(forall site,reached YU(dec_clock x)Ybm site ->Y7 site) ->
Yxq(dec_clock x)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm x t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\YdKS(Yaz op)h t r msg))) ->
Yxq(dec_clock x)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm x t pl bs p) /\(op=240 \/op=245)).
Proof.
intros D start main U P Sys Iter Time Sponge KeyGap Before After Arena Layout Sep Bank Joint Fields Old Arenas
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Facts & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
destruct Ops as[Yes|(Op & Push)];[exact Yes|exfalso].
destruct Facts as(Edge & _ & _ & _ & Damage).
exact(Yj4L input ctxt s0 k sys lower x kb D U P Sys Iter Time Sponge KeyGap Before After
Arena Layout Sep Bank Joint Fields Old _(w2n b)h t r rp p Site eq_refl Op Path E Arenas Push Edge Damage).
Qed.
End Setup.
End QdB6.

Module QdB7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QWp Qbgl QKJ Qvg QaQy QaRc QaIQ Qia Qb8 Qcc QaE QTj Qbh Qjp.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YihL(start s pre t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->
Yw0 s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaw s ev rec ->YzL s pre ev rec ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w t ->
record_words pre t rec ->Yw0 t msg.
Proof.
intros(((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain)Read Clear
(ws & item & L & _ & _ & _ & Loc & Prefix & _) ((A & C & _) & _)Up
(((_ & ((Et & Ct & _) & _) & _) & ((_ & Cache) & _) & _ & _ & Hi) & _)Keep
r p(e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge)Loss.
unfold YD in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:YaK s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yo4 s t ev rec _ _ Spill(proj1(Ypi _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i & Small & ->)|Above] & _).
- exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up)i ltac:(lia))).
- exact(Hi q Above). }
pose proof(Ylb t ev rec _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp & Ptr & _).
refine(Yfci s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge Hi
(Chain ev rec tail Cs)Read Clear Ptr Live Loc _(proj1(Cache ws item kb Prefix))Loss).
intros X Away _;exact Away.
Qed.
End QdB7.

Module QdB8.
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

Import Qig Qcay Q0F QbzF QaXW Qpx Qbnw Qave QaRc QcaY Qah Qb8 QaK Qap QaE Qbr QQ Qac QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YfKK(start h t y u en mid a last:S)second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p:
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo y ->
YwV y rp p ->YH6 y p msg ->
mapped h ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v) /\Yl y=Yl t) \/
(exists ex z q,r=Some(Exception(strlit "EvmErr")ex) /\Yl z=Yl t /\
FLOOKUP(locals z)(strlit "err")=Some ex /\evaluate(Yve,z)=(None,q) /\Yl y=Yl q)) ->
mapped en ->YG ev ->w2n rec+104<=w2n ev ->YZf u en mid t r ->
Yl mid=Yl last ->Yaw a ev rec ->Yw0 a msg ->
FLOOKUP(globals a)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") ->
Yvh ev rec a last ->False.
Proof.
intros Head Edge Damage M Run End Me Fr Gap Out Exit St Clear World Reject.
assert(Fl:YaU r)by(destruct End as[(v & -> & _)|(ex & w & q & -> & _)];[exact I|reflexivity]).
pose proof(YdpN u en mid t a last ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
assert(W:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals a)(strlit "ws")).
{ rewrite World;exact(Yao _ _(proj1 ws_pointer_after_init)(creation_body second,h)
(proj1 M)ltac:(destruct second;reflexivity)_ _ Run). }
enough(R:Yvh ev rec t y /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals t)(strlit "ws")).
{ destruct(Ycci start a y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p
Head(proj1(proj1 St)) (proj1(proj2(proj1 St))) (YvY ev rec a t y Back(proj1 R))
(eq_trans(proj2 R)W)Edge Damage)as(E & Bad).
exact(Clear rp p E Bad). }
destruct End as[(v & _ & Fin)|(exn & z & q & _ & Z & Err & Catch & Fin)].
- split;[exact(YIL ev rec t y Fin(proj1(proj1 Back)))|now rewrite(f_equal globals Fin:globals y=globals t)].
- pose proof(YP _ _ _ _ Run M)as Mt.
destruct(YaMQ start t y z q exn bs pl rows n bo arr tx log buf address msg fence first lo
Mt Z Err Catch Fin Head)as(e & cr & A & C & R).
pose proof(proj1(proj1(proj1 Back)))as(E & Cur & _).
unfold YD in E,A;rewrite E in A;injection A as <-.
rewrite Cur in C;injection C as <-.
split;[exact R|].
rewrite(f_equal globals Fin:globals y=globals q),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact Mt).
exact(Yao _ _(proj1 ws_pointer_after_init) (Yve,z)(proj1 Mz)eq_refl _ _ Catch).
Qed.
End QdB8.

Module QdB9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZi QhC QbOZ QWp QeD Qvg QYe Quw Qas QT QBZ QU QaK Qap QGB QaD QQ Qa6 Qab QJ Qaa QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YjNC input ctxt s0 k d kb ev rec(u t:S)v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_modify_state_commit)u ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->
Live ev rec(ev+n2w 112)%w u ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap M Arg Key LiveU Run.
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct LiveU as(((_ & Stack & _) & ((Rows & _) & _) & ((Ix & _) & Fields & Links) & _) & _).
pose proof(Rows L Seed)as At.
destruct(Y16 u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
destruct At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Range:Yol tx addr \/Yb4 u bs tx msg fence first addr).
{ destruct Key as[[Low|High]|Own];[left;left;lia|left;now right|now right]. }
destruct(YbRP u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Range Run)
as(_ & _ & _ & _ & _ & _ & Early).
intros a Low Upper;exact(Early a(conj Low Upper)).
Qed.
Lemma YlK8 input ctxt s0 k d kb ev rec(post u after:S)addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d after_sender post ->
Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->mapped post ->
Live ev rec(ev+n2w 112)%w u ->
YdeA s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory after a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap Mp Lu(_ & At & A & Key & v & t & Edit & E)q Low Upper.
rewrite(f_equal memory E:memory after=memory t).
exact(YjNC input ctxt s0 k d kb ev rec u t v addr D Site
(Yn _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ Mp At)
A Key Lu Edit q Low Upper).
Qed.
End Loss.
End QdB9.

Module QdCa.
Import string.
Import mlstring.
Import lemmas.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qma QbpR Q1H QWp QbPd QbTm Qbgl QKJ Qa5w Qvg QaRc QaIQ Qia Qb8 QZ Qcc QaE QbS QTj Qbh Qjp QnQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YjNP(start s pre u t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->
Yw0 s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaw s ev rec ->YzL s pre ev rec ->
YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u ->
record_words pre u rec ->Yaw t ev rec ->
(forall q,w2n rec<=w2n q ->memory t q=memory u q) ->
(forall q,88<=w2n q ->w2n q+8<=w2n bs ->memory t q=memory u q) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->Yw0 t msg.
Proof.
intros FullHead Read Clear Layout((A & C & _) & _)Up
(((_ & _ & _) & ((_ & Cache) & _) & _ & _ & Hi) & _)Keep((Et & Ct & _) & _)High Band World Good
r p(e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge)Loss.
pose proof FullHead as(((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain).
pose proof Layout as(ws & item & labels & _ & _ & _ & Loc & Prefix & _).
unfold YD in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:YaK s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yo4 s t ev rec _ _ Spill(proj1(Ypi _ _ _ _ _ N)))as Trans.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(AboveAll:YoX s t ev).
{ intros q I;rewrite High by lia;exact(Hi q I). }
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i & Small & ->)|Above] & _).
- rewrite High by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up)i ltac:(lia))).
- exact(AboveAll q Above). }
pose proof(Ylb t ev rec _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
destruct(YdC1 start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p
World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_ & No)]].
- refine(YdiS s u t ws item pl bs(proj1 Prefix) (proj1(Cache ws item kb Prefix))_ Change).
intros q Low Top;apply Band;[|exact Top].
pose proof(proj1 Prefix)as(_ & _ & _ & _ & Floor & _);unfold sourceBase in Floor;lia.
- destruct(Yatz root stack ev rec tail r p N Edge)as(prev & I & _).
destruct(Ylf _ _ _ _ _ N p prev I)as(Gap0 & Fr0).
exact(YdIr s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
- apply(No r);exists ev,rec,tail;auto.
Qed.
End QdCa.

Module QdCb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbDf Qa5x QPY QbzS Qcuv Qcjm QRK QaXW QWp Qas QY QU Qap QWz QaD QQ Qab QJ Qaa QN.
Import Qcuu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Watched:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yj5W post last ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Watched ev rec post ->
Ybnr s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yvh ev rec v last) \/
Yfip s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old(v & final & At & Key & L & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ybr3 ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(YPc post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Rec(conj Fields _))).
assert(Back:Yvh ev rec v final).
{ refine(YaQW ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Yjf List.In]in *;tauto. }
exact(YvY ev rec v final last Back(YIL ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(YcRL post v u ev rec Fr Gap High Move)as(Rec & Fields).
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+ unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+ exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap
(Yckf s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High)Lu Move).
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QdCb.

Module QdCc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qig QaUD QbDf QciO Qcax QaVk Qa5x QZi QaJh Qa5y QLy Qcay Qbrw Q0F QaPZ QaPg Qbrx QUL QdB7 QdB8 Qbry QbpR Qa4n QaXW Q1H QdB9 QdCa Qpx QWp Qaxv QaE6 QbjQ Qa9J Q4v Qci1 Qbgl QeD QKJ Qbnw Qave Qvg QaQy QaRc Qas QY QT Qah QU Qke Qau Qb8 Qqa Qan QaK QZ Qa1 QbF Qap QaE Qaj QaD QawO QbY QUu QaM QQ Qa6 Qab Qai QJ Qac QbA Q9n QTj Qaa QN QG Qad Qae.
Import QbOZ QbzT QbzS Qcuv QdCb.
Import Qcuu.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yek bs tx msg fence first).

Definition YeP0:=Yazl s bs pl rows n bo arr tx log buf address msg fence first lo.

Theorem YgBz(base y d h t:S)rp p r second input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->Yw0 s msg ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfk base bs pl rows n bo arr tx log buf address msg fence first lo y ->
YwV y rp p ->YH6 y p msg ->
reached YU s Yz d ->Yl d=Yl s ->reached Yz d(creation_body second)h ->
Yl h=Yl s ->evaluate(creation_body second,h)=(r,t) ->
((exists v,r=Some(panSem.Return v) /\Yl y=Yl t) \/
(exists ex w q,r=Some(Exception(strlit "EvmErr")ex) /\Yl w=Yl t /\
FLOOKUP(locals w)(strlit "err")=Some ex /\evaluate(Yve,w)=(None,q) /\Yl y=Yl q)) ->
Launch h ->YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
YeP0 h t second r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site Frame Via E Run End Good.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Iter Site)Via)as Handler.
intros(pre & u & ls & rt & mid & o & Exec & Eq & Origin & Entry & At & Out & Setup & Body & Flow & Get).
pose proof Setup as(ev & rec & Fr & Gap & Stack & PreStack & Slot & _ & Quiet & _ & (Current & _) & _ & (tail & root & stack & _ & _ & hp & _ & _ & _ & _ & _ & Up & _) & LivePre & Early & Resume & Commit & _).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & (Key & pm & Ptr & MsgAt) & Read & Post & Tail & Exit).
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ pose proof(YmY bs tx msg fence first h s(eq_sym E)Good)as Initial.
destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0 & addr0 & P0 & A0 & K0 & _).
destruct Current as(pm1 & addr1 & P1 & _ & A1 & B1 & _).
unfold Yj in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite <-(f_equal memory Eq:memory pre=memory(set_locals ls(dec_clock u)))in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
rewrite P0 in P1;injection P1 as <-.
rewrite A0 in A1;injection A1 as <-.
rewrite B1 in MsgAt;now injection MsgAt as <-. }
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
pose proof(YgEF s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as Slots.
destruct(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L & Record & Fields & Zero & Preserve & Transfer).
assert(AllSlots:forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->
Yj(set_var(strlit "sender")val(set_locals(locals x)z))ev i=Yj pre ev i).
{ intros i[old|[logslot|roomslot]];[apply Fields;tauto|apply Fields;tauto|apply Slots;assumption]. }
assert(Rpre:forall i,i<=96 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yj pre rec i).
{ intros i I;apply Record;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
pose proof(YfKw s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)
U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read Quiet)as WatchPost.
split;[exact WatchPost|].
assert(NoRefund:forall a,Live ev rec(ev+n2w 112)%w a ->record_words pre a rec ->
Yvh ev rec a last ->False).
{ intros a La Ra Reject.
refine(YfKK base h t y u _ mid a last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p
Head Edge Damage Mh Run End Me Fr Gap Out Exit(proj1(proj2(proj1(proj1 La))))
(YihL start s pre a ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Stack Up La Ra)
_ Reject).
destruct Layout as(ws & item & labels & _ & _ & _ & _ & Prefix & _).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Name & _).
pose proof La as((_ & ((_ & Cache) & _) & _) & _).
pose proof(proj1(Cache ws item kb Prefix))as(_ & _ & _ & _ & _ & NameA & _).
now rewrite(f_equal globals E:globals h=globals s),NameA,Name. }
destruct(YeBH _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ L Rpre Reject). }
assert(Cap:Yj x ev 216=panSem.Word(n2w 0)).
{ refine(YaUv _ _ _(proj1 Me)_ _ Caller).
- unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj AllSlots(eq_trans Zero Cap))))))_).
destruct(YaT9 h u x z second ls rt val Mh Origin Entry Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M0 Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals Frame:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(Yc3H s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow
(Ybi3 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack
Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
split;[exact Alive|].
destruct(Yj5W s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o
Mp Fr Gap Before After Flow WatchPost Alive)as[(v & Lv & Rec & Handles & Reject)|Done].
2:{ enough(ExitCase:exists hit,Ybmz s bs pl rows n bo arr tx log buf address msg fence first lo
(set_var(strlit "sender")val(set_locals(locals x)z))last ev rec ca o hit).
{ destruct ExitCase as([] & Case);[|exact Case].
destruct Case as(q & after & stop & who & Edit & Lq & RecQ & _ & _ & _ & StA & Hi & _ & _ & _ & _ & Next & RunA & Last).
pose proof(YlK8 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k d kb ev rec _ q after who D(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Iter Site))
(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))Order Before After Layout Fr Gap Mp Lq Edit)as Band.
assert(World:FLOOKUP(globals after)(strlit "ws")=FLOOKUP(globals h)(strlit "ws")).
{ exact(proj2(Yam _ _(proj1 ws_pointer_after_init) (creation_body second)h _ after
(proj1 Mh)ltac:(destruct second;reflexivity) (Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Post Next)))). }
assert(OldQ:record_words pre q rec).
{ intros i I;refine(eq_trans _(Rpre i I));apply RecQ;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YjNP start s pre q after ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
Full Saved Clean Layout Stack Up Lq OldQ StA Hi Band(eq_trans World
(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))Packet)as SafeA.
pose proof(Ya24 after stop ev rec o(path_mapped _ _ _ _ Mp Next)Fr Gap StA Flow RunA)as Refund.
exfalso;exact(YfKK base h t y u _ mid after last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p
Head Edge Damage Mh Run End Me Fr Gap Out Exit StA SafeA World
(YvY ev rec after stop last Refund(YIL ev rec stop last Last(proj1(proj1 Refund))))). }
refine(YgLa s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o
D Sys(Yn _ _ _ _ _ _ Iter Site)
(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))
U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(YhoH s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(YhoE s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Before After
Layout Mp Fr Gap Stack Align _).
exact(YhoD s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After
Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v Lv _ Reject).
intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem Yj5X(base y origin:S)rp p input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->Yw0 s msg ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yfk base bs pl rows n bo arr tx log buf address msg fence first lo y ->
YwV y rp p ->YH6 y p msg ->
Launch s ->
Yxq(s)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm origin t pl bs p) /\((op=240 /\YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/
(op=245 /\YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))) ->
Yxq(s)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm origin t pl bs p) /\((op=240 /\YeP0 h t false r) \/
(op=245 /\YeP0 h t true r))).
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Old
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Facts & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
pose proof(YmY bs tx msg fence first s h E Old)as Good.
destruct Ops as[(Op & Sender)|(Op & Sender)];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(YgBz base y _ h t rp p r false input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After
Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
- right;split;[exact Op|].
exact(YgBz base y _ h t rp p r true input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After
Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
Qed.
End Loss.
End QdCc.

Module Qc4c.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qma Qa9L QbpR Q1H QbPd QbTm Qbgl QY Qa5w Qvg QaRc Qia Qb8 Qcc QaE QbS QTj Qbh Qjp QnQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YihI(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->
Yw0 s msg ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yaw s ev rec ->

Yaw t ev rec ->
(forall i,i<64 ->(rec+n2w i)%w<>(rec+n2w 32)%w ->Yj t rec i=Yj s rec i) ->YoX s t ev ->
Yb5B s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->Yw0 t msg.
Proof.
intros FullHead Read Clear Layout((A & C & _) & _)
((Et & Ct & _) & _)Keep AboveAll Step World Good
r p(e1 & rec1 & tail1 & (A1 & C1 & Sp) & Edge)Loss.
pose proof FullHead as(((e & top & tail & root & stack & ((Act & Cur & _) & _) & N & Spill & _) & Full) & Chain).
pose proof Layout as(ws & item & labels & _ & _ & Placed & Loc & Prefix & Sep & Rows).
unfold YD in Act,A,Et;rewrite A in Act;injection Act as <-.
rewrite C in Cur;injection Cur as <-.
rewrite Et in A1;injection A1 as <-;rewrite Ct in C1;injection C1 as <-.
assert(Cs:YaK s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yo4 s t ev rec _ _ Spill(proj1(Ypi _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i & Small & ->)|Above] & Away).
- exact(Keep i ltac:(lia)Away).
- exact(AboveAll q Above). }
pose proof(Ylb t ev rec _ V _ Sp)as Same;injection Same as <-.
destruct(Full ev rec tail Cs)as((_ & _ & (_ & Tf & _) & _) & _).
destruct(YdC1 start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p
World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_ & No)]].
- destruct(Step ws item labels Placed Sep Rows Prefix)as(_ & End).
exact(YdiS s t t ws item pl bs(proj1 Prefix) (proj1 End) (fun _ _ _=>eq_refl)Change).
- destruct(Yatz root stack ev rec tail r p N Edge)as(prev & I & _).
destruct(Ylf _ _ _ _ _ N p prev I)as(Gap0 & Fr0).
exact(YdIr s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
- apply(No r);exists ev,rec,tail;auto.
Qed.
End Qc4c.

Module QdCd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Q0F QcIe QbzT Qc4c QbpR Qa4n Q1H Qbgl Qbnw Qave Qvg QaQy QaRc Qas QT Qan QaK Qa1 Qca Qaj QaD QQ Qa6 Qab Qai QJ QaW QTj Qaa QN QG Qaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Lost:=(Yazl s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yj51(y origin:S)rp p input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n log ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->Yw0 s msg ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yxq(s)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm origin t pl bs p) /\((op=240 /\Lost h t false r) \/
(op=245 /\Lost h t true r))) ->
Yxq(s)y(fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm origin t pl bs p) /\((op=240 /\Lost h t false r) \/
(op=245 /\Lost h t true r))).
Proof.
intros D start main Sys Iter U P Time Floor Order Before After KeyGap Layout Full Saved Clean Packet
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Facts & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(conj Facts Ops))End))))))))).
destruct End as[(v & R & _)|(ex & z & u & Err & _)];[now exists v|].
exfalso.
pose proof(Yn _ _ _ _ _ _ Iter Site)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Path))as Handler.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Handler)as Mh.
destruct Facts as(Edge & Loss & _ & World & _).
assert(Reject:forall second,reached Yz(Ybj(Ya2 s)pc)(creation_body second)h ->
Lost h t second r ->False).
{ intros second Via L.
destruct(YewM input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Time(N.le_trans _ _ _ Time(YaN _ _ _ _ Dispatch))Layout eq_refl Mh Floor
Order KeyGap After L(ex_intro _ ex Err))as(ev & rec & Orig & Now & Keep & High & _ & Step).
exact(YihI start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
Full Saved Clean Layout Orig Now(fun i I _=>Keep i ltac:(lia))High Step
(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))Packet rp p Edge Loss). }
destruct Ops as[(Op & L)|(Op & L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End QdCd.

Module QdCe.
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
Import Qig QIQ Q0F QbTo QzY QSu QbzT QaDC QSv Qc2H Qc2I Qa09 QE0 Q1H QaRb Qax5 QakG Qbgl QeD Qb9 Qamx Qvg QaRc QeH Qas QY QT Qah Qan QcW QaK QZ QbF Qbg QaE Qaj QaD QQ Qa6 Qab Qai QJ QaW Qac Qag QTj Qaa QN QG Qaz Qad Qbl Qaw.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yj54 input ctxt s0 k sys d(s h t:S)second r lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let boot:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot main sys ->reached main sys Yz d ->
reached Yz d(creation_body second)h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yl d=Yl s ->mapped h ->
w2n YF<=w2n bs ->Yah bs tx ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->
Yazl s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->
(exists x,r=Some(panSem.Return x)) ->
YuN boot s bs tx msg fence first ->YSq bs tx msg fence first s ->
Yw0 s msg ->Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yw0 t msg.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret Full Read Clear Packet World.
pose proof(Yn _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YgBA input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)
as(a & z & last & ev & rec & ca & sender & sp & m & v & Reach & Eval & Back & Mz & Fr & Sep & Room & Cap &
Empty & Ez & Cz & Ptr & Cm & Kind & Sc & Sp & Off & Size & Ca & From & Target & Tbl & Sender & K & High &
Orig & ActiveA & RoomA & Saved & Above & Commit & LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YaAy Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)
as(op & opened & child & cr & entry & final & out & Path & E & Msg & Tag & Open & At & _ & G & Act & C & _ &
Record & SavedMark & _ & Output & _ & Other & Call & End).
pose proof(YVL input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YTc op opened entry m ca ev rec child cr Mop
ltac:(change(Y7(Yl op));now rewrite E)
ltac:(unfold Ybd;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc & Bottom & Gap & Cut & Link & To & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(YKQ bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp & Kp).
pose proof(YTb op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbN _ _ _ _ At)(eq_sym(YbN _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch & Te & Ke & J).
rewrite Ge in J.
assert(Sw:YmC z entry bs tx msg fence first).
{ destruct Switch as(Preserve & Fields & Links).
split.
- intros owns Rt;exact(Preserve owns(Ya1 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws & item & L & _ & _ & _ & _ & _ & _ & Seed).
destruct Seed as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
destruct Dir as(_ & _ & _ & _ & _ & _ & J0 & _);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgF z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:YxK entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YaJL input ctxt s0 k lower entry final child cr m out D U P TimeE
(Yn _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)
as(Active & Continuation & Watch & Extra & ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yq in I by lia;lia. }
assert(Live:Yiq t cr ev rec(n2w 2)m).
{ assert(Q:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i Small Diff;unfold Yj;rewrite Memory;apply Watch.
split;[left;exists i;auto|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
pose proof(Q 0 ltac:(lia)ltac:(lia))as Base;unfold Yj in Base;rewrite !(proj1 WORD_ADD_0)in Base.
unfold Yiq;rewrite Base,!Q by lia;exact Record. }
refine(Yih2 boot s a z t ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb
Full Read Clear Layout Orig Saved Above Commit _ _ _ Live LayoutZ _ World Packet).
- intros q I;rewrite AboveChild by lia;apply High;lia.
- unfold YD;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- intros ws item Cache Work PL Top.
destruct Cache as(hp0 & _ & _ & _ & Low & Name & _).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(EntryName:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)Yz d _ _
(proj1(path_mapped _ _ _ _ M0 Site))eq_refl At)).
rewrite(f_equal globals Eq:globals d=globals s);exact Name. }
assert(Initial:Yqz z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1 & old & fresh & warm & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n hp1<=scratchStart)in Lim;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys
input ctxt s0 k lower entry final child cr m sender ca out
D U P Sys(Yn _ _ _ _ _ _ Dispatch At)ltac:(unfold sourceBase in Low;lia)Top Work(proj1 Work)EntryName Initial Call TimeE
(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Floor)
Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_ & Band).
intros q I H;rewrite Memory;exact(Band q I H).
Qed.
End QdCe.

Module QdCf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Q0F QdCe QbzT Qc4c QbpR Qa4n Q1H Qbgl Qbnw Qave Qvg QaQy QaRc Qas QT Qan QaK Qa1 Qca Qaj QaD QQ Qa6 Qab Qai QJ QaW QTj Qaa QN QG Qaz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Lost:=(Yazl s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YjMT(y origin:S)rp p input ctxt s0 k sys lower kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n(YE bs)+64<=w2n log ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YuN start s bs tx msg fence first ->YSq bs tx msg fence first s ->Yw0 s msg ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yxq(s)y(fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm origin t pl bs p) /\((op=240 /\Lost h t false r) \/
(op=245 /\Lost h t true r))) ->False.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After KeyGap Layout Full Saved Clean Packet
(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Returned & Facts & Ops) & End).
pose proof(Yn _ _ _ _ _ _ Iter Site)as Dispatch.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Path))as Handler.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Handler)as Mh.
destruct Facts as(Edge & Loss & _ & World & _).
assert(Reject:forall second,reached Yz(Ybj(Ya2 s)pc)(creation_body second)h ->
Lost h t second r ->False).
{ intros second Via L.
exact(Yj54 input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Dispatch Via U P Time(N.le_trans _ _ _ Time(YaN _ _ _ _ Dispatch))Layout eq_refl Mh Floor
Order KeyGap After L Returned Full Saved Clean Packet
(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))rp p Edge Loss). }
destruct Ops as[(Op & L)|(Op & L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End QdCf.

Module QdCg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaJh QLy Q0F QbpR Qa4n QaE6 Qa9J Q4v Qbgl Qbnw Qave Qvg QaQy QaRc QbYz QVK Qke QaK Qa1 QbF QaE QQ Qbp Qab QJ Qac Qag QTj QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Section Loss.
Context(start s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation Ready:=(YasR bs pl rows n bo arr tx log buf address msg fence first lo).
Hypotheses(Full:YuN start s bs tx msg fence first)
(Read:YSq bs tx msg fence first s)
(Clear:Yw0 s msg)
(Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma YfKy h pre second:
Ready s h pre second ->forall t,Yl t=Yl pre ->Yw0 t msg.
Proof.
intros(ev & rec & _ & _ & St & Stack & _ & _ & Ok & _ & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & _ & _ & _ & Up & _) & _)t F.
exact(YeSw start s pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb
Full Read Clear Layout St Stack Up Ok(eq_sym(f_equal(@Yx _)F)) (f_equal memaddrs F) (f_equal be F)).
Qed.

Lemma Yj53(h t:S)second r rp p:
mapped h ->YwV t rp p ->YH6 t p msg ->
Yc32 bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->
YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros M Edge Bad(pre & u & ls & rt & mid & Exec & _ & Path & Entry & Site & Out & Setup).
set(en:=set_locals ls(dec_clock u))in *.
destruct(Yz9 _ _ _ _ _ Path)as(z & E & Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as <-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev & rec & Fr & _ & _ & ((Ev & _ & Emp & _) & _) & _ & _ & _ & Good & _ & _ &
(tail & root & stack & _ & _ & hp & _ & _ & Room & Cap & _) & _).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YmY bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybd en)by(unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))
as(o & Body & Flow & Throw).
{ destruct(YavE en mid o Me Flow Body)as[(Back & ex & Fail)|Run].
- exfalso;pose proof(eq_trans Eq(eq_sym(eq_trans(Throw ex Fail)Back)))as F.
pose proof(YfKy h pre second Setup)as Clean.
exact(Clean t(eq_sym F)rp p Edge Bad).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YD in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YaDv en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex & -> & Body & Back)|(v & w & Body & _)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.

Lemma YfK4 d h t second r rp p:
Ybjg bs pl rows n bo arr tx log buf address msg fence first lo s ->
reached YU s Yz d ->Yl d=Yl s ->
reached Yz d(creation_body second)h ->Yl h=Yl s ->
mapped h ->creation_trace h t second r ->YwV t rp p ->YH6 t p msg ->
YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Setup Site Frame Hit E M[(ex & Early)|(pre & u & ls & rt & mid & Exec & Data & Origin & Enter & Root & Outcome)]Edge Loss.
- exfalso;exact(YfKy h t second(Setup _ second _ _ _ Site Frame Hit E Early eq_refl)t eq_refl rp p Edge Loss).
- apply(Yj53 h t second r rp p M Edge Loss).
exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome
(Setup _ second _ _ _ Site Frame Hit E Exec Logic.I))))))).
Qed.

Lemma YiiO(origin y:S)rp p:
mapped s ->Ybjg bs pl rows n bo arr tx log buf address msg fence first lo s ->
Yxq(s)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm origin t pl bs p) /\(op=240 \/op=245)) ->
Yxq(s)y(fun op h t r=>(YwV t rp p /\YH6 t p msg /\YVg h t pl bs msg rp p /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\Yadm origin t pl bs p) /\((op=240 /\YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/
(op=245 /\YaxL bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))).
Proof.
intros M Setup(pc & b & h & t & r & Pc & Fetch & Price & Kind & Site & Path & E & Run & (Facts & Ops) & End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite E;exact M).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v & Eq & _)|(ex & z & q & Eq & _)];[left;now exists v|right;now exists ex]. }
destruct Facts as(Edge & Loss & _).
destruct Ops as[Op|Op];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(YfK4 _ h t false r rp p Setup Site eq_refl Path E Mh(YO0 h t false r Mh Flow Run)Edge Loss).
- right;split;[exact Op|].
exact(YfK4 _ h t true r rp p Setup Site eq_refl Path E Mh(YO0 h t true r Mh Flow Run)Edge Loss).
Qed.
End Loss.
End QdCg.

Module Qc4d.
Import Qlj.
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
Import QaKh Qb4g Qada QGw QaW0 QabQ QcKb Qb99 Q1H Qtj Qb9 Qpa Qvg QY Qcz QcW Qa1 Qbj Qcc QaD QbE Qa5 QQ QJ QN.
Import Qc35 QcH QbK QdBM QU QOg Qac QaIM QcKc Qow QJ8 QuS.
Import Q4v Qbgl QTz Qave.
Import Qcjq QaXU Qr2 QaN.
Import Qcj4 QalU Qqk QwA.
Import QcaW Qbro QatP QaA Qas.
Import Qb3y.
Import QblD QdBN.
Import Qa4s QcuZ Qce QaE.
Import QdBO Qbnw.
Import QaRc Qlg.
Import QaQy.
Import QdBP QanK Qab QaQ Qaa QG QbwR Qcy Qc6 QaH Qay.
Import Qcuy QdBQ QbKk Qih Qaw QR6.
Import QdBR Qbii Qan QhR.
Import QT QbjT Qbnu Qai Qaz.
Import QdBS QdBT Qbnv.
Import QdBU QbYg QdZ Qau.
Import QdBV QbYh.
Import QdBW QblL.
Import Qazo Qpx Q8y Qci7 QdBX QbrE Qdi Qa8r.
Import QcaY QbaZ Qa4n QbpR.
Import Qcjr QaIu Qc36 QdBZ.
Import QdB1 Qa6.
Import QdB4 QeD.
Import Qckz Qcvz.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import Qgx Qj3 Qc38 QdB5 Qc4a Qc4b QdB6 QTj QbjT QdCc QdCd QdCf QdCg Qa9J QaE6 QXH QfO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Local Abbreviation Good:=(fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YzF bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcz.finish_body).

Local Abbreviation Valid:=(fun x:S=>Layout x /\G x /\Good x /\Boundary x /\
Yek bs tx msg fence first x /\Y7 x /\Yln x /\FLOOKUP(globals x)Yd2=Some(ValWord kb)).

Lemma Yccg traceCut input ctxt s0 k sys lower:
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(YE bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start driver head ->mapped head ->mapped start ->Yho start pl ->w2n pl+64<=w2n bs ->w2n YF<=w2n pl ->w2n kb+128<=w2n pl ->
Ya9 start pl ->w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
Yah bs tx ->lo<=w2n stop ->0<traceCut ->(exists depth,Yys 1 head=Some depth) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->traceCut<clock x ->Valid x) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->
traceCut<clock x ->Yw0 x msg.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive(depth & Meter)Prior Pl Bo Fit Before After Low Addr x Trace On Strict.
apply NNPP;intro Fail.
destruct(Ylrn head msg traceCut Valid depth Meter Prior x Trace On ltac:(lia)Fail)
as(a & b & r & p0 & P & O & I & N & Lt & Rest).
destruct Rest as(Va & Vb & Clear & Edge & Loss).
pose proof Va as(La & Ga & GoodA & (Sep & Bank & Joint) & Ready & Arena & Fuel & Key).
pose proof(proj1(proj2(proj2 Ready)))as Read.
pose proof(proj2(proj1(proj2 Ga)))as Fields.
pose proof(proj1 Sep)as ReservedHead.
pose proof(YfY5 start a b r p0 bs pl tx msg fence first ReservedHead Read Clear Loss)as Writer.
destruct(YaQ YI YU(dec_clock a))as(j & W).
destruct(YeF a O)as(w & Enter & Pos & Cl).
pose proof(Yn _ _ _ _ _ _ Seen(Ycf head a P))as Loop.
assert(AtA:reached QG.entry_call start YU(dec_clock a))
by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl)).
pose proof(path_mapped _ _ _ _ Mh(Ycf head a P))as Ma.
rewrite Start in AtA,ReservedHead,La,Sep,Bank,Mstart,Digits,Sys,Unpaired,Pairs,Nib.
pose proof(Yn _ _ _ _ _ _ Path(Ycf head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
enough(Pending:Yqy(dec_clock a)b j Yb93).
{ destruct(Ye4e _ _ _ Pending)as[Finish|Launch].
- exfalso;pose proof(QbaZ.continuing_cleanup(dec_clock a)b j Ma I N Finish)as Clean.
assert(NoCache:~cache_step a b pl bs msg).
{ intro Keep.
pose proof(proj1(proj2(proj2(proj2 Vb))))as PostB.
unfold Boundary in PostB;rewrite Start in PostB.
exact(Ylru input ctxt s0 k lower sys head a b
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb
D Mstart(Yad guestAst _ s0 D)Sys MainIter Unpaired Pairs TimeSys
PL Before After OutOrder BA Limit SP Nib(YjS input ctxt s0 k sys driver head D Sys Path)OrderK Fit Low Addr Pl Bo Ga La
(conj Sep(conj Bank Joint))PostB Ready Clear Clean Keep r p0 Edge Loss). }
apply(YjM2 input ctxt s0 k lower sys head a b
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb
D Mstart(Yad guestAst _ s0 D)Sys MainIter Unpaired Pairs TimeSys
PL Before After OutOrder BA Limit SP Nib(YjS input ctxt s0 k sys driver head D Sys Path)OrderK Fit Low Addr Pl Bo Ga La
(conj Sep(conj Bank Joint))Ready GoodA r p0).
refine(YlrC start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
a b r p0 Ma Ga(proj1 Va) (proj1 Vb)GoodA(proj1(proj2(proj2(proj2 Va))))Ready
Fit Before After Low Addr ltac:(lia)Pl Bo I NoCache _).
exact(Ylrj start(dec_clock a)b bs pl rows n bo arr tx log buf address msg fence first lo r p0
Ma Clean(proj1(proj1(proj2(proj2(proj2 Vb)))))Edge Loss).
- pose proof(Yh2b start a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0
Ma Launch(proj1(proj1(proj2(proj2(proj2 Vb))))) (proj1(proj1(proj1(proj2(proj2(proj2 Va))))))Read(proj1 Va)GoodA Clear Edge Loss)as Class.
pose proof(Yktl bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After
Arena La Sep Bank Joint Fields(YmY bs tx msg fence first a(dec_clock a)eq_refl Ready)
(proj1(proj1 GoodA))Clear)as Setup.
pose proof(Yktb bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After
Arena La Sep Bank Joint Fields(YmY bs tx msg fence first a(dec_clock a)eq_refl Ready)Clear)as Paid.
assert(ArenasAt:forall site,reached YU(dec_clock a)Ybm site ->Y7 site).
{ intros site SiteR.
pose proof(Yn _ _ _ _ _ _ MainIter SiteR)as AtSite.
refine(YvP input ctxt s0 k lower site D Unpaired Pairs(Yn _ _ _ _ _ _ Sys AtSite)_).
exact(N.le_trans _ _ _ TimeSys(YwH _ _ _ _ AtSite)). }
pose proof(Ycxr bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After
Arena La Sep Bank Joint Fields(YmY bs tx msg fence first a(dec_clock a)eq_refl Ready)
(proj1(proj1 GoodA)))as Creation.
pose proof(YmY bs tx msg fence first a(dec_clock a)eq_refl Ready)as TickReady.
pose proof(Ycy5(set_clock k s0)a _ _ _ _ _(proj1 Sep))as TickHead.
pose proof(YiR _ a(dec_clock a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)as TickLayout.
assert(TickClear:Yw0(dec_clock a)msg).
{ intros rp par E0 BadEdge;exact(Clear rp par(YaCx(dec_clock a)a rp par eq_refl E0)BadEdge). }
refine(YjMT(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo b a r p0
input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After KeyGap
TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)_).
refine(Yj51(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo b a r p0
input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After KeyGap
TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)_).
refine(Yj5X(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo start b a r p0
input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After
TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)
(proj1(proj1(proj2(proj2(proj2 Vb)))))Edge Loss TickReady _).
refine(YiiO(set_clock k s0) (dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo kb
TickHead(proj1(proj2(proj2 TickReady)))TickClear TickLayout a b r p0 Ma Creation _).
refine(Yih0 bs pl rows n bo arr tx log buf address msg fence first lo b r p0
input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After
Arena La Sep Bank Joint Fields(YmY bs tx msg fence first a(dec_clock a)eq_refl Ready)ArenasAt _).
refine(Yj4f start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0
Ma(proj1(proj1(proj2(proj2(proj2 Vb)))))ArenasAt Paid(conj Edge Loss)_).
exact(YknS start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0
Ma(proj1(proj1(proj2(proj2(proj2 Vb)))))ArenasAt Setup(conj Edge Loss)Class). }
refine(Ylq9 input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)
(YmY bs tx msg fence first a(dec_clock a)eq_refl Ready)
(proj1(proj2 Ga))
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)
Before After(YiR _ a(dec_clock a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)
(proj2(proj2(proj1(proj2(proj2(proj2 Vb))))))
(YTP(set_clock k s0)bs pl rows n bo arr tx log buf address msg fence first lo a Sep)
(Ytk _ a(dec_clock a)eq_refl ltac:(change(clock a-1<=clock a);lia)Bank)Joint Edge Writer _).
refine(Ylrb(set_clock k s0)a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
Mstart AtA Arena GoodA La Before After Sep Bank Fuel Edge Writer _).
refine(Ylrg input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j
D Mstart(Yad guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib(YjS input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path)PL Before After
OutOrder BA Limit KeyGap Kpl Ga Key Addr ltac:(lia)Len GoodA Ready La Edge Writer _).
refine(Ylrf input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j
D Mstart(Yad guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib PL Before After
ltac:(lia)BA ltac:(lia)KeyGap Kpl Ga Key Ready La Edge Writer _).
refine(Ylre input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)Fields Before After La Sep Bank Joint Ready Edge Writer _).
refine(Ylrh input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Sys MainIter Unpaired Pairs TimeSys Before After Fields Key Kpl PL La Sep Bank Joint Fuel Edge Writer _).
refine(Ylq7 input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Sys(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))
Unpaired Pairs TimeSys ltac:(lia)Before After KeyGap Sep Bank Joint La Fuel Edge Writer _).
refine(Ylrd input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Mstart Ma AtA Arena Fuel SP PL Sep Bank La Edge Writer _).
refine(Ylrc input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Ma AtA Key Arena Before After PL Sep Bank La Edge Writer _).
refine(Ylq8 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j
D Mstart Ma AtA Digits PL ReservedHead La Edge Writer _).
exact(Ylra input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D AtA
(path_mapped _ _ _ _ Mh(Ycf head a P))ReservedHead La I W Edge Writer).
Qed.

Lemma YgY5 cut traceCut input ctxt s0 k sys lower:
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n(YE bs)+64<=w2n log ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start driver head ->mapped head ->mapped start ->Yho start pl ->w2n pl+64<=w2n bs ->w2n YF<=w2n pl ->w2n kb+128<=w2n pl ->
Ya9 start pl ->w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
Yah bs tx ->lo<=w2n stop ->0<traceCut ->cut<=traceCut ->(exists depth,Yys 1 head=Some depth) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->traceCut<clock x ->Valid x) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
YfYq start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut ->
False.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive BoundCut(depth & Meter)Prior Pl Bo Fit Before After Low Addr(x & y & en & z & result & Trace & On & Iter & Next & Bound &
Cy & Gy & By & Bad & Cx & Gx & Old & Bx & At & M & Ge & Ce & H & R & Run & Time & Lost & Flow & ReturnFrame & View & Cache &
child & rec & parent & prev & kind & message & rest & Chain & Link & Nk & Ahead & Cur & Tag & Parked & Calls & Target & ParentLive & Entry & ParentReady & Rows).
assert(ArmLoss:(forall u last,reached body en YdO u ->Ya u(strlit "child")child ->
Ya u(strlit "kind")(n2w 2) ->evaluate(YdO,u)=(Some result,last) ->
Yl last=Yl z ->YHj en u parent prev bs tx msg fence first ->
YekN bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev)).
{ intros u last Visit Ch Kind Dispatch End(Ev & Rc & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
assert(NotGood:~Good last).
{ intro Ok;apply Lost;exact(Yvi bs pl rows n bo arr tx log buf address msg fence first lo last z(eq_sym End)Ok). }
destruct(YeF x On)as(w & Enter & Pos & Cl).
pose proof(Yn _ _ _ _ _ _ Seen(Ycf head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof(Yn _ _ _ _ _ _ BodyAt(Yn _ _ _ _ _ _ At Visit))as Site.
rewrite Start in Site.
destruct(YeD input ctxt s0 k _ _ u(strlit "evm_empty")D Site(or_introl eq_refl))as(empty & Empty).
refine(YifD start bs pl rows n bo arr tx log buf msg fence first packet address
en u last result parent prev child empty Mu Ev Rc Kind Ch Empty Visit Before After Flow Dispatch NotGood _ _).
- intros rv E;exists y;exact(conj By(eq_trans(ReturnFrame rv E)(eq_sym End))).
- destruct(YaNS u last _(proj1 Mu)Dispatch)as(Evr & Cvr).
refine(YbAS last z parent prev _(View parent prev _ _)).
+ intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
+ unfold YD;rewrite <-(f_equal globals End:globals last=globals z),Evr;exact Ev.
+ rewrite <-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
assert(Safe:Yw0 x msg).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
exact(Yccg traceCut input ctxt s0 k sys lower Sys Path Unpaired Pairs TimeSys KeyGap
D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive(ex_intro _ depth Meter)
Prior Pl Bo Fit Before After Low Addr x Trace On ltac:(lia)). }
destruct(classic(kind=n2w 2))as[->|Other].
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
destruct(Prior x Trace On ltac:(lia))as(_ & _ & _ & _ & Ready & _).
assert(Matched:Yj x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YaGp x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:YgG bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws & item & L & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base).
exists prior;split;[now exists rn,L|exact Base]. }
destruct(YeF x On)as(w & Enter & Pos & Cl).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof Bx as OldBoundary.
rewrite Start in Sys,Mstart,Unpaired,Pairs,Nib,Bx.
refine(Yk42 start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo OldBoundary H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M ArmLoss _ _).
{ intros sn mid Frame Pre Ret.
destruct(YcN3 x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest
(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS & MatchS & ExS).
rewrite Start in Ce.
exact(Ye1q kb input ctxt s0 k lower sys head x en sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Mstart(Yad guestAst _ s0 D)Sys(Yn _ _ _ _ _ _ BodyAt At)
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(YjS input ctxt s0 k sys driver head D Sys Path)OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(Yek9 input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Mstart(Yad guestAst _ s0 D)Sys(Yn _ _ _ _ _ _ BodyAt At)
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(YjS input ctxt s0 k sys driver head D Sys Path)OrderK
(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
- exfalso.
destruct(YeTS start bs pl rows n bo arr tx log buf msg fence first packet address
x en child rec _ parent prev kind message Bx H Chain Link)as(Act & LinkEn).
assert(Ok:result<>Error)by(destruct Flow as[(v & ->)|(v & ->)];discriminate).
destruct(Yar5 en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)
as(u & last & Site & Ev & Rc & Ch & K & Ms & Frame & Dispatch & End & Code & Dom & Mark & MemMark & Off & Size & _).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(BadLast:~Good last)by(intro Yes;apply Lost;exact(Yvi bs pl rows n bo arr tx log buf address msg fence first lo last z(eq_sym End)Yes)).
pose proof(switch_packet_live en u parent prev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo
Frame Before After ParentLive)as LiveU.
pose proof(YkL8 en u child rec parent prev kind message bs pl rows n bo arr tx log buf address msg fence first lo
(Entry Other)Cur LinkEn Act Ev Frame LiveU)as Active.
assert(Vlast:return_view last parent prev).
{ destruct(YaNS u last _(proj1 Mu)Dispatch)as(Evr & Cvr).
refine(YbAS last z parent prev _(View parent prev _ _)).
- intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
- unfold YD;rewrite <-(f_equal globals End:globals last=globals z),Evr;exact Ev.
- rewrite <-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
destruct(YjGk start bs pl rows n bo arr tx log buf msg fence first packet address
en u last result parent prev kind Mu Ev Rc K Other Site Before After Flow Dispatch BadLast
(fun rv E=>ex_intro _ y(conj By(eq_trans(ReturnFrame rv E)(eq_sym End))))Vlast)
as(p & v & o & Which & ArmSite & Arm & OkArm & Fail).
destruct Fail as[(BadArm & ViewArm)|(-> & Range)].
{
destruct(YhvT bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop kb
Bx Chain H Before After M Ge(Entry Other)Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Ce Active BadArm Cache)as(Damage & _).
refine(Safe rec parent _ Damage).
exists child,rec,((parent,prev)::rest);split;[exact Chain|now left]. }
apply Range.
exact(YcQq head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Ge(Entry Other)Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
Qed.
End Cleanup.
End Qc4d.

Module Qc4e.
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
Import QcKa QaIM QatA Q1H Q8y Qbj QbE Qa5 Qcy Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YfQJ head a b(C G:state 64 F->Prop):
(forall x y,Yl y=Yl x ->C x ->G x ->C y /\G y) ->C a ->G a ->Good head ->YbtN head(fun x=>C x /\G x)a b ->
(exists pre,QbE.driver_prefix head pre /\Yal Yap pre=true /\
Yl a=Yl(dec_clock pre) /\clock b<clock pre /\
forall x,QbE.driver_prefix head x ->clock pre<=clock x ->(C x /\G x) /\Good x) \/
exists cut,clock b<cut /\
(forall x,QbE.driver_prefix head x ->cut<=clock x ->C x /\G x) /\
(forall x,QbE.driver_prefix head x ->cut<clock x ->Good x) /\
YcWT bs pl rows n bo arr tx log buf address msg fence first lo head cut C.
Proof.
intros Move Ca Ga Seed(pre & Prefix & On & Frame & Lt).
pose proof Prefix as Trace.
assert(Path:QbE.driver_prefix head pre).
{ clear Trace On Frame Lt;induction Prefix as[|x y T IH P Guard Z Run].
- constructor.
- exact(QbE.prefix_next head x y P Guard Run). }
assert(States:forall x,QbE.driver_prefix head x ->clock pre<=clock x ->C x /\G x).
{ intros x Visit Earlier;exact(Yd2m head _ pre x Prefix Visit(Move a pre(eq_sym Frame)Ca Ga)Earlier). }
pose proof Frame as Entry;pose proof Path as Path0;clear Frame Path Trace.
assert(First:Good pre /\layout_trace head Good pre \/
exists cut,clock pre<=cut /\(forall x,QbE.driver_prefix head x ->cut<clock x ->Good x) /\
YcWT bs pl rows n bo arr tx log buf address msg fence first lo head cut C).
{ clear States Lt Entry Path0.
induction Prefix as[|x y Trace IH P Guard[Layout State]Run].
- left;split;[exact(Yvi bs pl rows n bo arr tx log buf address msg fence first lo head(YcY head)eq_refl Seed)|constructor].
- destruct(IH Guard)as[(Yes & Earlier)|(cut & Bound & Rest)].
+ pose proof(layout_next head Good x y Earlier P Guard Yes Run)as Through.
destruct(classic(Good y))as[Ok|No];[left;auto|].
right;exists(clock y);split;[lia|split].
* intros z Path Lt;exact(Ylpz head Good y z Through Path Lt).
* exists x,y;exact(conj P(conj Guard(conj Run(conj On(conj(N.le_refl _)
(conj Layout(conj(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl Yes)No))))))).
+ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
right;exists cut;split;[lia|exact Rest]. }
destruct First as[(Yes & Tr)|(cut & Bound & Rest)].
- left;exists pre;refine(conj Path0(conj On(conj Entry(conj Lt _)))).
intros x P Le;exact(conj(States x P Le)(Yd2m head Good pre x Tr P Yes Le)).
- right;exists cut;split;[lia|split;[|exact Rest]].
intros z P Earlier;exact(States z P ltac:(lia)).
Qed.
End Head.
End Qc4e.

Module Qc4f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbKe QaW0 QciU QciY QXH QbOO Qcjp Q1H QiF QhR Qpx QcaF Qtj Q4v Qave QbwJ Qvg Q8y Quw QdA Qas QY QT Qau QR6 Qan Qbj QaE Qaj Qc6 QaD Qpb QbE Qa5 QQ QaQ Qa6 QlT Qcy Qbp Qab Qai QcL QJ Qaa QN QG Qaz Qeu QdZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma YfQS input ctxt s0 k sys head lower bound cut kb(G:S->Prop)dst:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->
reached QG.entry_call start driver head ->lower<=bound ->bound<cut ->Yq7 head bound ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->bound<clock x ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first lo x /\YbL start x /\
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) ->
(forall x,QbE.driver_prefix head x ->cut<=clock x ->Layout start kb x /\G x) ->
(forall x,QbE.driver_prefix head x ->cut<=clock x ->Good x) ->
(forall x,G x ->YbT x tx) ->
(forall v,G v ->Ybx v msg) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall v,G v ->exists cell dir floor packet stop,
lo=w2n packet+96 /\w2n msg+176<=w2n packet /\lo<=w2n stop /\
w2n log+YH<=w2n bo /\w2n bo+88<=w2n arr /\w2n log+YH<=floor /\
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock v)) ->
(forall v,G v ->Yabn(dec_clock v)bs pl rows n bo arr tx log buf address msg fence first) ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)Yd2=Some(ValWord kb)) ->
Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg) ->YfO head tx ->
YwM(dec_clock(YcY head)) ->
Yok bs tx msg fence first(dec_clock(YcY head)) ->
Yah bs tx ->
forall pre,QbE.driver_prefix head pre ->Yal Yap pre=true ->cut<=clock pre ->
Yek bs tx msg fence first(dec_clock pre).
Proof.
intros D start U P Sys Path Time Sponge KeyGap At LeBound EarlyClock Credit Before After Past States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed Order.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
intros pre TracePre OnPre CutPre;apply NNPP;intro Paid.
destruct(YgzZ bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower bound head kb G dst pre D At Sys Path Time U P Credit LeBound ltac:(lia)Sponge Before KeyGap After ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed TracePre OnPre
(fun z Pz BoundZ=>States z Pz ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia))Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey(path_mapped _ _ _ _ M At)
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Paid Order)as(TraceLoss & Boundary).
refine(YgzR bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb head pre(Layout start kb)G D At Sponge
(fun en PathEn BoundEn=>YlZ start en Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))TracePre OnPre Paid(path_mapped _ _ _ _ M At)Boundary
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Sys Path U P Time Before After KeyGap Kpl PL StableKey
(fun z Pz BoundZ=>conj(Orders z(proj2(States z Pz ltac:(lia))))
(conj(proj1(proj1(Earlier z Pz ltac:(lia)))) (proj1(States z Pz ltac:(lia)))))SP Nib
(fun z Pz BoundZ=>conj(WarmOrd z(proj2(States z Pz ltac:(lia))))
(Storage z(proj2(States z Pz ltac:(lia)))))_ Order).
apply(YggG bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower head(clock pre) (Layout start kb)G D U P ltac:(lia) (path_mapped _ _ _ _ M At)At
(fun en PathEn BoundEn=>YvP input ctxt s0 k lower en D U P PathEn ltac:(lia))
(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))
(fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))
(fun z Pz BoundZ=>Earlier z Pz ltac:(lia))).
- intros z Pz GuardZ BoundZ LayoutZ Gz(Separated & Banked & JointZ)OldZ.
pose proof(Yn _ _ _ _ _ _ Path(Ycf head z Pz))as SL.
destruct(YeF z GuardZ)as(wz & EnterZ & PosZ & ClZ).
pose proof(reached_child _ _ _ _ _ _ SL(while_body_run _ _ _ wz EnterZ PosZ ClZ))as SI.
split.
+ exact(YgLU bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(YlZ start z Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
+ split.
* exact(YgL5 bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(YlZ start z Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ
(proj1(proj1(Earlier z Pz ltac:(lia)))) (fun h Eq=>proj1(YpZ z h(Credit z Pz GuardZ ltac:(lia))Eq))).
* split.
-- exact(YgLs bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After
(YlZ start z Ycc lower M(Qau.Yad guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ
(proj1(proj1(Earlier z Pz ltac:(lia))))).
-- split.
2:{ intros yy;exact(Yhem(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb yy D Sys SI U P Time Sponge
(YiR start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)
Order Before After). }
exact(Yf3s(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb D Sys SI U P Time Sponge Order Before After
(YiR start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)).
- exact TraceLoss.
Qed.
End LogCases.
End Qc4f.

Module QbYO.
Import Qcf Qag.
Import Qcc.
Import Qb95 Qbro QatP.
Import Qcs4 QZe.
Import QasL.
Import QalQ.
Import Qbwn.
Import QTj.
Import Qb9.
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
Import QN QQ Qtj Qas QT Qcz Qni QdO.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaR QaXU QdA QY Qpa Qr2 QaD Qb3n Qac QJ QLE Qc5 Qh8 Qa1 Qep QyC QqQ Qah QcO QU QiR Qoc.
Import QbGC Qvg Q8y Qbdt QcHe.
Import QcHh Qpx Qazo Qqx QaCh QGm Qcj QcW Qvk QaL Qpb.
Import QaA Qbpy.
Import HostMemory.
Import QciM Q4v Qbgl QaRc Qave QTz Qbnw QbjT.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yccj(s t:S)msg:
Yl t=Yl s ->Yw0 s msg ->Yw0 t msg.
Proof.
intros Frame Clear r p Edge Bad.
apply(Clear r p(YaCx t s r p(eq_sym Frame)Edge)).
change(YH6(Yl s)p msg);rewrite <-Frame;exact Bad.
Qed.
Section StorageFinish.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start(F:=HostMemory.HostMemory).
Let Layout := (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Definition YfaS(x y:S):Prop:=
forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->
eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv x YfB ep ->
evaluate(YfB,ep)=(None,y) ->Yl en=Yl ep ->reached YfB ep Qcz.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yj en ptr 16=panSem.Word(n2w 2) ->Layout z /\G z.

Lemma YhcH(x y:S):
Yek bs tx msg fence first x ->Yw0 x msg ->
YfaS x y ->
Yhby start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y.
Proof.
intros(_ & _ & Saved & _)Clear Create ep en z result Epi Test At Arm Same Visit Men Ge Ce High Exit Run.
right;split.
- intros child rec parent prev kind message rest Chain Link Kind.
exact(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)
(conj Chain(or_introl eq_refl))))))).
- assert(Flow:(exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)).
{ destruct Exit as[(rv & Eq & _)|(ex & Eq & _)];[left;now exists rv|right;now exists ex]. }
split;[intros ptr Ptr Two;exact(proj1(Create ep en z result Epi Test At Arm Same Visit Flow Run ptr Ptr Two))|].
intros _(child & rec & parent & prev & rest & Chain & Overlap);exfalso.
apply(Clear rec parent);[exists child,rec,((parent,prev)::rest);exact(conj Chain(or_introl eq_refl))|now left].
Qed.
End StorageFinish.
End QbYO.

Module Qc4g.
Import asm.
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
Import Qam0 QbPe QblD Q1H QbTB Q8i QadU Qvg Qa5v QabO Q9E Qb3y Qas QY Qyl Qa2 QU QBk QTm Qm5 QatP QZ Qap QaE Qm4 QaD Qbr QQ QOg Qcf Qac QN QBl Q8r Qai0.
Import Qtj Qni QbM.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(Yae true::Yie)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Yiio(start s t:S)kb ev rec r bs pl rows n bo arr tx log buf address msg fence first lo(head:S)cell dir floor packet stop:
let builder:=BuilderKeyBuffer buf in
let Good:=fun x:S=>Yfj x bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YkO s ev rec ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YHC,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Layout Gs.
pose proof(proj1 Ix)as(Act & Cur & (empty & Emp) & Stack).
destruct(YaGr s t r ev empty(proj1 M)Act Emp Run Flow M)
as(x & z & Mx & G & Dx & Bx & Clear & Push & End).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yyu s x ev rec Slots Bank)as Bk.
assert(Sx:Ya0 x ev rec).
{ split;[unfold YD;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base & sp & cap & fp & top & L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)
Mx Fr Sx Push Flow')as((Ez & Cz & _) & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbD k _(Ybw k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(KeysT:forall k,List.In k(Yae true::Yie) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))tail_registered _ Kk)x z _(proj1 Mx)Push). }
eapply YuC;[exact M|exact Dom|exact Be|intros;apply KeysT;now right|apply KeysT;now left| |exact Gs].
intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption. }
exact(YcbQ start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t
(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx))
(eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))K
ltac:(intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption)Layout).
Qed.

Theorem Yijj(start head u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:
let builder:=BuilderKeyBuffer buf in
let lo:=w2n packet+96 in
let Good:=fun s:S=>Yfj s bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yckc head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(Yyw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo
(Gu & Iu & Bank & Cu & Pu & Logs & Fu & ReservedLog & Clear & Capacity)Arm Ok Lu Active.
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YD in E,A.
rewrite A in E;injection E as <-;exact Clear. }
pose proof(Y4Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]
Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YoZ Yc0 YHC _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c & Succ & Tail).
destruct(Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc & Ic & Fields).
assert(Bc:YkO c parent previous).
{ apply(Yyu u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold Yzi;cbn in Hit |- *;tauto. }
pose proof(YP _ _ _ _ Succ Mu)as Mc.
destruct(YfbZ start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
u c child parent previous Mu Fr Above Ch Iu Cu Pu
Logs Fu Active Lu Succ)
as[Lc|Conflict];[|contradiction].
exact(Yiio start c v kb parent previous o bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop Before After Mc Fr Low Gap Bc Ic Tail Ok Lc Gc).
Qed.

Lemma Yijl(start head mid u v:S)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:
let lo:=w2n packet+96 in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped u ->YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
w2n child+280<=w2n parent ->Ya u(strlit "child")child ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Yl u=Yl(Ye2 mid parent previous) ->
Yckc head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->
evaluate(Yyw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->
packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->
storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok Layout Live.
refine(Yijj start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok
(YcCK start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout)_).
destruct Ready as(_ & Ix & _ & _ & _ & _ & _ & Res & _).
assert(Unique:forall e,YD u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold YD in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After Live).
Qed.
End Qc4g.

Module QcKg.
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
Import HostMemory.
Import asm.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcH QjB QcKe QaKh QbYB Qb4g Qc4g QbPe Qae7 Qckj QcKf Qh0 Qr2 Qada Q6g QcKd QabQ QTz Q8L Qvg Q8y Qa5v QaRc Qas QY Qah Qjq Qce Qcz QuS Qp7 QatP QaE QaD QbK QJ8 QQ Qab QJ Qac QaS Qaa QN QG QcE.
Import QcsX Qpa Qtj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yk41 input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YzF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->
YjD before en ->Yw0 before msg ->
(exists ws item,YaA before ws item /\YaA en ws item) ->
YBl bs pl rows n bo arr tx log buf msg fence first en ->
Yq9 before en child rec parent prev(n2w 2)message rest ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->
packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->
mapped en ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
reached QG.entry_call start Qcz.finish_body en ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->
(forall sn mid,Yl sn=Yl en ->evaluate(Yco,sn)=(None,mid) ->
returned_deposit en sn mid child message ->Yj mid child 160=panSem.Word(n2w 0) /\
(forall low,YaG low(globals en) ->YaG low(globals mid)) /\
((exists L,Ybs en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L /\
~Ybs mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->
False) /\
(exists ws item,YaA en ws item /\Yb7 mid ws bs /\YjX pl bs msg item /\
YbB mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->
YdpQ head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache(sn & mid & u & last & Site & Frame & K & Ch & Ms & Pre &
Gm & Mm & Records & Replay & High & Keys & Choice & At & Child & Kind & Msg &
Shift & Dispatch & End & Mark & Mem & Saved).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Yn _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(YeD input ctxt s0 k _ _ u(strlit "evm_empty")D StartU(or_introl eq_refl))as(e0 & Empty0).
pose proof Target as(_ & _ & _ & _ & _ & _ & _ & ParentFrame & _).
assert(Arms:forall t o,evaluate(YiG,u)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t).
{ intros t o PrefixRun Flow.
destruct(YbES _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)
as(p & v & Name & Which & Seen & Run & FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in *.
assert(Eq:Yl x=Yl u)by reflexivity.
enough(BothEnd:storage_layout start v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v).
{ exact(conj(YiR start v t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After FrameV(proj1 BothEnd))
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v t FrameV(proj2 BothEnd))). }
assert(Cell:Yj u child 160=Yj mid child 160).
{ unfold Yj;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z & Ret & Rest)],Which as[(F' & P)|(Z' & P)];try contradiction.
- subst p.
pose proof Parked as(_ & ev & r & par & pr & tag & m & (_ & _ & (empty & Empty) & _) & _).
pose proof Target as(_ & _ & _ & Fr & _ & _ & _ & _ & _ & Act & _).
assert(Me:mapped sn)by(change(mapped(Yl sn));rewrite Frame;exact M).
assert(Ae:YD sn child)by(change(YD(Yl sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))
by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
pose proof(YgX9 start before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest
Parked Target sn Before After Layout ParentLive Frame)as Seed.
destruct(YfOi head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
start kb en parent en sn mid child message empty(proj1 M)Me
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre
(YiR start en sn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Layout)Seed)
as[Returned|(Post & State & Grow)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(Yck6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
en sn mid child message empty(proj1 M)Me
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)
Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_ & Protect & _)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].

refine(proj1(YfXe start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches M Mm Gm Replay(Ybjz en sn mid child Frame Protect)Parked Target High State _
(eq_trans Eq Shift)(YahC en u x parent prev bs tx msg fence first Eq Saved)Before After Post _
(path_mapped _ _ _ _ M Seen)Name Run Flow)Pl Bo).
+ intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+ exact(YgX5 before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)child rec parent prev message rest
Parked Target mid High State).
- destruct(Cache sn mid Frame Pre Ret)as(_ & Grow & Reduce & Prefix).
destruct Rest as(Live & Setter & Words).
pose proof Prefix as(ws & item & Old & _ & _ & New).
pose proof(YelR start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow
(eq_trans Eq Shift)(YahC en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_ & _ & _ & _ & Bottom & Room & Ahead & Fr & Gap & _).
subst p.
assert(Both:storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb /\
packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)).
{ apply NNPP;intro Damage;apply Reduce;
exact(YfOm start before en mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb
child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
refine(Yijl start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
Before After(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo(eq_trans Eq Shift)Ready Run Flow(proj1 Both) (proj2 Both)).
} }
enough(BothEnd:storage_layout start last bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last).
{ exact(conj(YiR start last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym End) (proj1 BothEnd))
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last z(eq_sym End) (proj2 BothEnd))). }
change(evaluate(Seq YiG YiF,u)=(Some result,last))in Dispatch;
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YiG,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Body).
+ exact(Arms last _ Body(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YP _ _ _ _ Body Mu)as Mt.
assert(Ev:YD t parent).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
destruct(Arms t None Body(or_introl eq_refl))as(Lt & Gt).
split;[|exact(Yft8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t last parent _ Mt ParentFrame Ev Dispatch Gt)].
exact(Yhcu start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After t last parent _
Mt ParentFrame Ev Dispatch Lt).
Qed.
End QcKg.

Module Qc4h.
Import Qcs Qdj.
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
Import QGw QaKh QbYn Qcvx QcaX Qb4g QaW0 QcKg Qckz QbwU QbYO Qr2 QaIM Q1H Qtj Q4v Qpa Qcvz QTz Qvg Q8y QaRc QY QT Qau Qan Qa1 QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YfYa input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let lo:=w2n packet+96 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys Ybv mid ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->
Yl mid=Yl(dec_clock x) ->clock mid<=clock x ->
G mid ->YgG bs pl rows n bo arr tx log buf address msg fence first lo mid ->
storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x ->
Yek bs tx msg fence first mid ->Yw0 mid msg ->
Yfj mid bs pl rows n bo arr tx log buf address msg fence first lo ->
forall y,YfaS start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb mid y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs
y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two.
pose proof(path_mapped _ _ _ _ Mstart(Yn _ _ _ _ _ _ Sys Path))as Mm.
change(Yl mid=Yl x)in X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite <-X;exact Mm).
pose proof(YmY bs tx msg fence first mid x(eq_sym X)Rmid)as Ready.
pose proof(Yccj mid x msg(eq_sym X)Clear)as Safe.
destruct(Ybpb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb
x mid ep en Mx
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x(eq_sym X)Gmid)
(YiR start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym X)Cmid)Bx
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo mid(dec_clock x) (eq_sym X)Logs)
Fit Before After Low Addr X Epi Test Same)as(M & Ge & Ce & H & R & Cache & _).
pose proof Bx as(Sep & Bank & Joint).
destruct(YWR start x ep en Bank Test Same H)as(child & rec & parent & prev & kind & message & rest & Target).
pose proof Target as(Chain & Link & _ & _ & _ & _ & _ & _ & _ & _ & Cur & _ & _ & Tag & _).
rewrite Cur in Ptr;injection Ptr as <-;rewrite Tag in Two;injection Two as ->.
pose proof(YcLo start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(Yeh3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x mid ep en child rec parent prev(n2w 2)message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(YaFz bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(Ygn x mid en tx msg(Ygl x mid tx msg X)
(Ygn mid ep en tx msg Restore(Ygl ep en tx msg Same)))as Calls.
pose proof(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:Yj x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YaGp x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:YgG bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws & item & L0 & _ & _ & _ & _ & _ & _ & prior & (rn & Data) & Base).
exists prior;split;[now exists rn,L0|exact Base]. }
refine(Yk41 input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl(Yn _ _ _ _ _ _ Sys Here)Flow _ _).
{ intros sn post Frame Pre Ret.
destruct(YcN3 x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest
(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS & MatchS & ExS).
exact(Ye1q kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest
D Mstart(Yad guestAst _ s0 D)Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(Yek9 input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest
D Mstart(Yad guestAst _ s0 D)Sys Here
Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK
(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End Qc4h.

Module Qb4h.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qkh QcsR QTB Qas QY QT QX0 QU QJ7 Qqa Qp7 QZ QaD Qge Qj8 QQ Qgr Qab Qbn QJ Qac QbW Q81 Qbls QaJQ Qie Qim QazE QmP QaR QN Qaq Qar QG Qaz QaO Qad QeE Qcd Qae.
Import Qaa3 QaWZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition protected_regions {F}(s t:state 64 F)bs tx msg fence first:Prop:=
YeG s t bs tx msg fence first /\
forall extra,YZ s bs tx msg fence first extra ->
forall b len x,extra b len ->w2n msg+176<=w2n b ->YA b len x ->memory t x=memory s x.

Lemma Ya7t {F}(s u t:state 64 F)bs tx msg fence first:
protected_regions s u bs tx msg fence first ->protected_regions u t bs tx msg fence first ->
protected_regions s t bs tx msg fence first.
Proof.
intros(A & K)(B & L);split;[exact(YpL s u t _ _ _ _ _ A B)|].
intros extra Rt b len x O Low Cell;destruct(A extra Rt)as(more & Ru & Inc).
exact(eq_trans(L more Ru b len x(Inc b len O)Low Cell) (K extra Rt b len x O Low Cell)).
Qed.

Lemma protected_frame {F}(s u t:state 64 F)bs tx msg fence first:
Yl t=Yl u ->protected_regions s u bs tx msg fence first ->
protected_regions s t bs tx msg fence first.
Proof.
intros E(A & K);split;[exact(Yt6 s u t _ _ _ _ _ E A)|].
intros;rewrite(f_equal(@memory _ _)E:memory t=memory u);eapply K;eassumption.
Qed.

Theorem YlCf {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->Ybs s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value /\reached QG.entry_call start(Yh guestFn_jset)s /\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s /\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->protected_regions s t bs tx msg fence first.
Proof.
intros Ms Facts Before After Slot T K Cases;split.
{ exact(YhjJ start s t bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret Ms Facts Before After Slot T K Cases). }
intros extra Rt base len x Item Low Cell.
destruct Facts as(prior & (rn & N & _ & D & _ & R & O & _) & _).
set(owns:=fun b len=>extra b len \/YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:YZ s bs tx msg fence first owns)by exact(Yp6 s bs tx msg fence first extra _ Rt R).
assert(Old:owns base len)by now left.
assert(Outside:forall hp,Yo s hp ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+YH)).
{ intros hp H;destruct Pair as(top & old & fresh & warm & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Bounds base len Old);unfold YA in Cell;lia. }
assert(Own:owns log YH)by(right;left;left;unfold Ybp;right;right;right;left;right;split;reflexivity).
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YCk QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
assert(Buf:owns(YE bs)64)by(right;left;left;unfold Ybp;right;right;right;left;left;left;split;reflexivity).
destruct(Yd3n en fin bs tx msg fence first(Build_record_table 64 52 56 8)tab(YE bs)value rv owns
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)
(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (Yddd en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)
Se Te Ke Ve Ev)as(_ & Words & _).
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin), (Words base len x Old Cell).
destruct(Outside hp H);apply Jf;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YaDN QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
now rewrite Mem.
+ destruct(Ya0W s en bs tx log msg fence first hp next _ rn tab owns
M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x(or_introl(proj1(Outside hp H))) (proj2(Outside hp H)))).
refine(proj1(proj2(YbxN en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields
(Build_record_table 64 52 56 8)tab rv owns ltac:(intros;now right)Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te Ev _))base len x Old Cell).
intros _ h q _((_ & Field) & _)Ready;change(Yj en tx 64=Word(Yv q))in Field;rewrite Se in Field.
assert(q=r)by(apply(Ya6 en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End Qb4h.

Module QdCh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qkh Qaa3 QCE QaWZ QbC5 Qas QU QGT Qt5 Qp7 Qij QaD QQ Qh7 Qaf Qao Qbwu QJ QN QG Qaz Qav Qaeo.
Import Qb4h.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem YhjR {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=Yaib::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
Ybs u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->protected_regions u t bs tx msg fence first.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(YaB0 u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(Ybl6 u f Yaib rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(YcK u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(protected_frame u z(empty_locals(set_locals(locals u)z))_ _ _ _ _ eq_refl _).
refine(Ya7t u en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns R;exists owns;split;[exact(YUd u en _ _ _ _ _ owns eq_refl R)|auto]. }
refine(YlCf start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qh7.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawp)as ->.
destruct(YaYE false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawn)as ->.
right;exact(conj Visit Body).
Qed.
End QdCh.

Module QdCi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbL Qbe QaB Qkh Qaa3 QCE QaGd Qa6V QaQ8 Qc0B QdP Qas QY QT QX0 QU Qro Qdl Qqa Qp7 QlZ Qij QaD QQ Qa6 Qat Qv3 Qab Qbn QDh Qh7 QJ Qac Qci3 Qaa QaR QN Qa3 QG Qaz Qby QDy Qad Qae.
Import QxD.
Import Qb4h QdCh Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Theorem YlCq {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yzj e ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->protected_regions e t bs tx msg fence first.
Proof.
intros builder P M0 At(Early & _)KeyGap After Sk So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
pose proof(YD8(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDo e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:protected_regions e x2 bs tx msg fence first).
{ split.
2:{ intros extra Rt b len x Reg Low Cell.
destruct Rt as(_ & _ & _ & _ & _ & _ & _ & _ & TFp & FMp & _).
unfold YA in Cell;apply W;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ e bs tx msg fence first owns)by exact(Yp6 e bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(G:globals x2=globals e)by exact(eq_trans G2 G1).
refine(Yc5R e x2 bs tx msg fence first h h owns(YE bs)64 RO Hp _ Al
(conj(N.le_refl _)Hi) (or_introl Early)ltac:(lia)_ _ _(eq_trans Dom2 D1) (eq_trans B2 B1)_).
- unfold Yo;now rewrite G.
- exists(YE bs),64;split;[|lia]. right;left;left;unfold Ybp;right;right;right;left;left;left;split;reflexivity.
- now rewrite G.
- now rewrite G.
- intros;apply W;lia. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Move:forall x y,Yl y=Yl x ->protected_regions e x bs tx msg fence first ->protected_regions e y bs tx msg fence first)
by(intros x y;apply protected_frame).
eapply(Move t2);[reflexivity|].
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- refine(Ya7t e x2 t2 _ _ _ _ _ Pair2 _).
exact(YhjR start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y6N _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yaa h(n2w 32)));lia. }
set(stop:=Yaa h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(Yv0 x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,Yaa;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Ya7t e x2 t4 _ _ _ _ _ Pair2 _).
refine(Ya7t x2 x5 t4 _ _ _ _ _ _ _).
+ split.
2:{ intros own R0 b len x Reg Low Cell.
destruct R0 as(h0 & _ & _ & _ & Ptr0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Ptr:Yo x2 h).
{ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
unfold Yo in Ptr0,Ptr;rewrite Ptr in Ptr0;injection Ptr0 as <-.
specialize(Bounds b len Reg);unfold YA in Cell;apply Keep;lia. }
intros owns R0;exists owns;split;[|auto].
refine(YsX x2 x5 _ _ _ _ _ owns h stop R0 _).
constructor.
* unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
* unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
* unfold stop,Yaa;apply aligned_align.
* lia.
* apply RestG;discriminate.
* apply RestG;discriminate.
* exact(eq_trans D5 D4').
* exact(eq_trans B5 B4).
* exact Keep.
+ exact(YhjR start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QdCi.

Module Qc4i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qh9 Qd6 Qbe Qkh Qa1V QDj Qa9B Qxu QPb QaVh QCE Qaqw QaWZ QcHN Qbww QaGx Qa9C QaWQ Qas QY QT QX0 Qa2 Qy3 Qp7 QZ Qap QFC Qij QaD QaV QhE Qnf QQ Qa6 QEi QeV Qv3 Qab Qbn Qd7 Qh7 QJ Qag Qis Qci3 QaS5 Qaa QmP QaR QN QtW Qa3 QG QBl Qk5 Qaz Qby Qad Qae.
Import Qb4h QdCi Qac Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yc2P {F}(h x:state 64 F)bs tx msg fence first ev rec addr:=
protected_regions h x bs tx msg fence first /\cellP x ev rec addr(memory h addr).

Lemma YgHE {F}(h x y:state 64 F)bs tx msg fence first ev rec addr:
Yl y=Yl x ->Yc2P h x bs tx msg fence first ev rec addr ->
Yc2P h y bs tx msg fence first ev rec addr.
Proof.
intros E(R & C);exact(conj(protected_frame h x y _ _ _ _ _ E R)
(cellP_data x y ev rec addr _(f_equal(@Yx _)E)C)).
Qed.


Lemma YeTT {F}(s t:state 64 F)bs tx msg fence first:
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
YeG s t bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros Keep Reg;split;[exact Reg|].
intros owns(hp & _ & _ & _ & _ & _ & Bound & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
b len x O Low Cell.
specialize(Bounds b len O);unfold YA in Cell;change(w2n hp<=scratchStart)in Bound;apply Keep;lia.
Qed.
Theorem YlDM {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab) ->
scratchStart<=w2n rec ->Yel ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Yc2P h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold YA in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\protected_regions h x bs tx msg fence first /\(forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(Ya7t h x y _ _ _ _ _ PairX _).
apply YeTT;[intros;now rewrite(f_equal fst E:memory y=memory x)|].
intros owns Rt;exists owns;split;[|auto].
apply(Yiz x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(Yx7 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:protected_regions h h bs tx msg fence first)by(split;[intros owns Rt;exists owns;auto|intros;reflexivity]).
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t
(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(YCm _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ refine(Ya7t h x z _ _ _ _ _ PairX _).
apply YeTT;[exact LowW|].
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(YsX x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YBk _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs & A & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(Yaae x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(Ya7t h x z _ _ _ _ _ PairX _).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
split.
2:{ intros extra Rt base len a O Above Cell;unfold YA in Cell.
destruct Rt as(_ & _ & _ & _ & _ & _ & _ & BTp & TFp & FMp & _).
apply Words;right;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/YR bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ x bs tx msg fence first owns)by exact(Yp6 x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top & _ & _ & _ & Ptr & A & Lim & _).
refine(Yc5R x z bs tx msg fence first top top owns kb 32 RO Ptr _ A
(conj(N.le_refl _)Lim) (or_intror Kgap)ltac:(lia)_ _ _ D B Words).
* unfold Yo;now rewrite G.
* exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold Ybp;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
* now rewrite G.
* now rewrite G.
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YMg x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current
(YIs x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YaEO h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YMg x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current
(YIs x z ev rec Fr Gap(YaeK x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(YbAo start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YbaE bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ refine(Ya7t h x z _ _ _ _ _ PairX _).
refine(Ya7t x en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns Rt;exists owns;split;[exact(YUd x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(YlCq start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk)So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qc4i.

Module QdCj.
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
Import Qkh Qaa3 Qig QcH QJf Q3j QjB QDj Qh0 QvN QaGY QCE Qvg Qctn Qa9C Qb4h Qc4i Qas QY QT Qah QU QR6 QeO Qel QQH QFB QaDp QaBA Qy3 QEK Qp7 QaK Qap Qawa QuH QaD QacC QaV QhE QQ Qbp Qv3 Qab Qai QaH Qcf Qaf Qc1 QJ Qac Qag Qni QiU Qaa Q6C QN QEZ QdO QG Qay QaO QhH Qad Qeu.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Theorem YlDE input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya0 s ev rec ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
Yel ev rec addr ->Yen ev rec addr ->cellP s ev rec addr(memory s addr) ->
(exists w q,YaA s w q /\YaA t w q) /\
protected_regions s t bs tx msg fence first /\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL
(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows)Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(Ybaa input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as <-;rename K0s into Key.
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
split.
{ exists ws,cache;split;[exact(proj1 Prefix)|].
set(Post:=Yb7 t ws bs /\YbB t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Ylu ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ destruct Result as(_ & Qt & _);exact(proj1(proj2(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)))). }
refine(Y6d Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lo Before After _ Call).
intros h y r Hit Eq Body Good.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yddu start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)
as(Ry & Py & Saved & St).
split;[exact Ry|split;[|exact St]].
destruct(YffO start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r ws cache
ltac:(lia)ltac:(lia)Sep(conj(YnS s h ws bs Eq Placed) (YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Py0 & Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(YgX y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
-
exact(Yxj ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op Yz4)by(unfold op;cbn;auto 9).
set(en:=YaY s(n2w op)).
pose proof(Yis _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(Ytm op))h ->
Yl h=Yl s ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
Yc2P s y bs tx msg fence first ev rec addr).
{
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhF s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YlDM start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)
as(Reg & Cy).
split;[|now rewrite Mem in Cy].
refine(Ya7t s h y _ _ _ _ _(protected_frame s s h _ _ _ _ _ Eq _)Reg).
split;[intros owns Q;exists owns;auto|intros;reflexivity]. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Yc2P s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main sys en z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(YgHE s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main sys en z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 Ms)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(YgHE s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaQ YI Yz s)as(kk & W).

destruct(YgY s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z & j & WorkDispatch & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Action z _ Run Logic.I)as(Reg & _ & _ & Keep).
split;[exact(protected_frame s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg & Lz & _ & Az);pose proof(YP _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
split.
+ refine(protected_frame s u t _ _ _ _ _ End _).
refine(Ya7t s z u _ _ _ _ _ Reg _).
destruct(YsT entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
apply YeTT;[intros;apply Words;lia|].
intros owns O;exists owns;split;[|auto].
pose proof O as(hp & _ & _ & _ & Hp & Al & Max & _).
refine(YsX z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+ rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QdCj.

Module QcKh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa6V Qy3 Qap Qij QtW.


Import Qaqw QaWQ QLx Qxu QEj Qd1 Qis QaQ7 Qbe QEi Qnf Qag Qbr.

Import QHj Qjf Qgw Qfq Qd6 QZ QFC.


Import Qab QY Qaa QaGx QhE Qk5 QbQ Qet QoH QeL Qer Qam QaE QjE QdX.
Import ListNotations.
Lemma YcEo {F}(x y:state 64 F)ev rec l:
Yx y=Yx x ->
placeP x ev rec l /\Yab x ev ->placeP y ev rec l /\Yab y ev.
Proof. intros E(A & B);exact(conj(placeP_data x y ev rec l E A)(Yej x y ev E B)). Qed.

Lemma Yddt {F}(x z:state 64 F)ev rec l:
YG ev ->w2n rec+104<=w2n ev ->placeP x ev rec l /\Yab x ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
placeP z ev rec l /\Yab z ev.
Proof.
intros Fr Gap((Live & Pl & Cell) & Buf)Keys Words.
pose proof(Ycz x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->Yj z ev i=Yj x ev i).
{ intros i I;unfold Yj;apply Words;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(YIs x z ev rec Fr Gap Keys(fun a K=>Words a ltac:(lia))Live)|split].
+ intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+ now rewrite Same by lia.
- apply(Yio x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold Ymm in I;lia|exact Buf].
Qed.

Theorem YlDL {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb l r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
placeP h ev rec l /\Yab h ev ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
placeP t ev rec l /\Yab t ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YaAd(Yh guestFn_op_tstore)h(fun x=>placeP x ev rec l /\Yab x ev)
(fun x y H _ _ W=>YcEo x y ev rec l H W)YJD _ M tstore_checked r t
Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Bank & Meter)En Body Flow.
split;[exact(Y1I _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex & Cur & Empty & Sx).
unfold YcE in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+ exact(Ybzc x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+ apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(Ybv4(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Flow(Yej x _ ev eq_refl Meter)).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args b ls rt(proj1 Mx)En)as(-> & Width).
exact(Ya7y(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Flow(Yej x _ ev eq_refl Meter)).
- intros x b ls rt o z At W(vs & A & L & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbP 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YcEo x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(Yddt x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(Yddt x z ev rec l Fr Gap W).
+ exact(YaeK x z args b ls rt o(YcV _ _ _ _(proj1 M)At)En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End QcKh.

Module QbYP.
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
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qjf Qan Qga QaK Qm4 QaV8 Qhk QaV Qsg Qp1 QQ QbZ QbS Qbp Qab Qai QaH QCW QJ QiU Qaa QN QkW QG Qay QgS Que Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Import QaGx QFB Qy3 QEK FirstDirectRows QEj Qap QaG Qby Qaz QaD Qa6.

Import Qag Qac QeO QhH Qa9E QcKh QhE QbQ QBE QoH Qet Qb8 QsG Qel QY QZ.
Theorem Yd2Z {F}(s t:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->placeP s ev rec l /\Yab s ev ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->
placeP t ev rec l /\Yab t ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 93)))).
pose proof(Yhy s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YR5 h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YR7 h bs pl rows n bo arr tx log builder msg fence first ev kb
(YR6 h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 93))=(r,z) ->Yaf r ->
placeP z ev rec l /\Yab z ev).
{ intros z r Step Good.
refine(Yx6(YaY s(n2w 93))z _ _ _
(fun x=>placeP x ev rec l /\Yab x ev)r tstore_route
(YwS _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(YcEo x y ev rec l Eq).
- intros y o Body Flow.
exact(YlDL h y bs pl rows n bo arr tx log builder msg fence first ev rec kb l o
Ms Ready(proj1(proj1(proj1(proj1 Live))))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }

split.
2:{ refine(proj2(YaiS s t ev rec _ Fetch Ms Fr Gap(conj(proj1(proj1(proj1 Live)))(proj2 Live))_ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St & _) & Buf);exact(conj(proj1 St)Buf). }
set(en:=YaY s(n2w 93)).
rename Ms into M;rename Run into Call.
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t(n2w 93)kk(proj1 M)Fetch Call W)as(z & j & Cost & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End QbYP.

Module QbjZ.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import SourceSemantics.
Import Qkh QcH Qqx Qbib QaDB Qf3 Q1H QiF QaUz Qart Qvg QbwX QbS8 Qas QL4 QY QT QR6 Qan QatP QoU QaK QZ Qf7 QaE QaD Qpb QQ QaQ QbS Qbp QqM Qai QJ Qaa QaR QN QG QaO Qeu.
Import Qa05.
Import QaDT.
Import Qap Qaq Qfq Qb4h Qcvh Qp1 QeJ QjA QeX Qt3 Qjz QnQ QhE Qjf Qgw Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.


Import Qkh.
Theorem Yb7e {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:
mapped s ->evaluate(Yz,s)=(None,t) ->
nested_frames root stack((ev,rec)::tail) ->Yo s hp ->
xinv ev rec tail l s ->Ycn s bs tx msg fence first((ev,rec)::tail) ->
YeG s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yef s p b len ->
forall x,YA b len x ->memory t x=memory s x) ->
placeP t ev rec l ->YdV s t ev rec ->
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp(Stack & Pack & _) (owns & R & Own)Pass Heap(Exec & Place)Obs Hot.
pose proof Pack as(Act & Tl & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _).
assert(High:forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
{ intros x H;apply Obs;split;[now right|intro E;rewrite E in H;rewrite Yq in H by(pose proof(w2n_lt ev);lia);lia]. }
assert(Keep:forall p r,List.In(p,r)((ev,rec)::tail) ->forall x,YdW s p x ->memory t x=memory s x).
{ intros p r I x Cell.
assert(Full:Ycp s p r)by exact(YccB s ev rec tail Act Tl p r I).
assert(Pr:YG p).
{ destruct I as[E|I];[injection E as <- <-;exact Fr|exact(proj2(Ylf _ _ _ _ _ N p r I))]. }
destruct(YaXP s p r hp(Yev s p r Full)Hp Pr x Cell)as[H|H].
- destruct(YIC s p r hp x(Yev s p r Full)Pr Hp Cell H)as(b & len & Seg & C).
exact(Heap p r I b len Seg x C).
- destruct I as[E|I].
+ injection E as <- <-;apply Hot;[exact Cell|pose proof(Ycz s ev rec Stack);lia].
+ destruct(Ylf _ _ _ _ _ N p r I)as(A & _);apply High;lia. }
split.
- split;[exact Exec|split;[|exact Place]].
exact(YQP s t root stack ev rec tail hp N Pack Hp D(Yeo1 s t M Run)
(Keep ev rec(or_introl eq_refl))High(fun p r b len I=>Heap p r(or_intror I)b len)).
- split;[|exact Obs].
destruct(Pass owns R)as(more & T & Add).
exists more;split;[exact T|].
intros p r I b len Seg.
pose proof(Ya8f s t p r b len(YccB s ev rec tail Act Tl p r I)(Keep p r I)Seg)as Old.
destruct(Own p r I b len Old)as(O & B);exact(conj(Add b len O)B).
Qed.

Theorem Ykjm {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:
mapped s ->evaluate(Yz,s)=(None,t) ->
nested_frames root stack((ev,rec)::tail) ->Yo s hp ->
xinv ev rec tail l s ->Ycn s bs tx msg fence first((ev,rec)::tail) ->
protected_regions s t bs tx msg fence first ->
placeP t ev rec l ->YdV s t ev rec ->
(forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp Inv Chain(Pass & Safe)Place Obs Hot.
refine(Yb7e s t root stack ev rec tail l bs tx msg fence first hp
M Run N Hp Inv Chain Pass _ Place Obs Hot).
destruct Chain as(owns & R & Own);intros p r I b len Seg x Cell.
destruct(Own p r I b len Seg)as(A & B).
exact(Safe owns R b len x A B Cell).
Qed.
End QbjZ.

Module Qc4j.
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
Import Qkh Qaa3 Qig QcH QJf Q3j QjB QDj Qh0 QvN QaGY QCE Qvg Qctn Qa9C Qb4h Qc4i Qas QY QT Qah QU QR6 QeO Qel QQH QFB QaDp QaBA Qy3 QEK Qp7 QaK Qap Qawa QuH QaD QacC QaV QhE QQ Qbp Qv3 Qab Qai QaH Qcf Qaf Qc1 QJ Qac Qag Qni QiU Qaa Q6C QN QEZ QdO QG Qay QaO QhH Qad Qeu.
Import QZ QdCj Qa9E QbYP QbjZ Qart QL4 Qf7 QqM Qga Qp1 QbQ QbS.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Theorem YlDK input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya0 s ev rec ->
YbT s tx ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s Yan=Some(ValWord(n2w 93)) ->
evaluate(Yz,s)=(None,t) ->

nested_frames root stack((ev,rec)::tail) ->Ydp s ev ->
rj_inv s ev rec tail l bs tx msg fence first s ->Yab s ev ->
rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL Layout Fetch Call N Align(X & C & _)Buf.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(Ybaa input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as <-;rename K0s into Key.
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & HiKey).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).

pose proof X as(Exec & Packet & Place).
destruct(Yd2Z s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap(conj(conj Exec Place)Buf)R Key Low88 ltac:(lia)Before After Journal Cap K0 Order Fetch Call)as(Post & Bt).
destruct(Ycc3 s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap(conj Exec Align)R Key Low88 ltac:(lia)Before After Journal Cap K0 Order Fetch Call)as((_ & Obs) & _).
split;[|exact Bt].
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
change(w2n hp<=scratchStart)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Packet)as Full.
assert(KeepOwned:forall x,YdW s ev x ->scratchStart<=w2n x ->
protected_regions s t bs tx msg fence first /\memory t x=memory s x).
{ intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Top x Own High)
as(Cls & Hand & Unt & Rx & Cell).
assert(Skip:x<>(ev+n2w 32)%w /\x<>(ev+n2w 40)%w).
{ destruct(YxU s ev rec hp x(Yev s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Top;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(YlDE input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x
D M Base Sys Path Time U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call
(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)). }

refine(Ykjm s t root stack ev rec tail l bs tx msg fence first hp Ms Call N Hp X C _ Post Obs(fun x A H=>proj2(KeepOwned x A H))).
destruct Full as(tab & keys & nodes & ord & max & size & stride & Name & _).
refine(proj1(KeepOwned(ev+n2w 88)%w _ ltac:(rewrite Off by lia;change(scratchStart<=w2n ev)in Pf;lia))).
left;exists tab;split;[exact Name|now left].
Qed.
End Qc4j.

Module Qc4k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qqx QiF Qpx QnJ Q4v Qbue Qb3T Qb3V Qb3U QbJW Qvg Q8y QdA Qas QY QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE QbQ Qaj Qc6 QuH QbE Qa5 QQ QaQ Qcy Qab Qai QaH Qor QJ Qac Qaa QN QG Qay Qeu.
Import QcjY Qc4j QhR QbS8 QR6 Qau QCE QaD QaO.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import Ast.
Import ListNotations.

Lemma YlCr input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
YbT x tx ->Yln x ->
FLOOKUP(globals x)Yd2=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 93)) ->
Head y /\YbL start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Ix0 & W0 & _).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Yd7e input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(Y1Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))
as(Ix & child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.


pose proof(Yad guestAst _ s0 D)as Base.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in TimeSys;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Fen:YbT en tx).
{ apply(Yhg x en tx Fields);intros;reflexivity. }
pose proof(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof Len as(ws & item & items & _ & _ & _ & _ & _ & _ & Rows).
split.
- refine(YlDK input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l
D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1(proj1 J)))Fen Key Kpl PL Len Fetch Call N _ J Buf).
destruct Meter as(base & credit & (_ & e & r0 & Ev & _ & Align & _) & _).
change(YD en e)in Ev;unfold YD in Ev;rewrite E in Ev;injection Ev as <-;exact Align.
- split.
+ exact(YhkF input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1 J))Fen Rows
(Y1Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))Fetch Call).
+ right;intros old Ro.
assert(FloorT:forall tab,Yj en tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab Slot;pose proof(Fen(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
exact(proj1(Yd21 input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower first(n2w 0)address lo old
D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1(proj1 J)))FloorT Ro Fetch Call)).
Qed.
End Qc4k.

Module Qc4l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqx Q1H QiF QhR QbG4 Qpx QbG5 Q4v QcI6 Qvg QdA QT Qan QaK Qdi Qa1 Qbj Qca Qak QaD QbE Qa5 QaQ Qcy Qbp Qai QaH QcO QJ QN Qkf QG Qay Qeu.
Import Qcbl Qb35 Qc4k QR6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YfwK start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yq7 head cut ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
YbT x tx /\exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->
w2n pl+64<=w2n bs ->
YbbS start head cut bs pl rows n bo arr tx log buf address msg fence first lo Ya1X ->
YbbS start head cut bs pl rows n bo arr tx log buf address msg fence first lo Ycfd.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.

pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)93)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhjN _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields & kb & Kpl & Key & Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in *.
exact(YlCr input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo
D U P Sys Path Time Floor Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc4l.

Module QckA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbDo Qh8 QT Qep QU Qdu Qa1 Qbj QbE Q43 Qa5 QaQ Qcy QaH QaC QbrK QJ Qac QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body := (Yh guestFn_process_unchecked_system_transaction).

 
Theorem Yh03 {F}(head mid b ep last:state 64 F)rv:
code head=Yi ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head Ybv mid ->Ya mid(strlit "done")(n2w 1) ->
evaluate(Ybv,mid)=(None,b) ->
evaluate(Qep.epilogue_call,mid)=(None,ep) ->
evaluate(YfB,ep)=(None,b) ->
exists z,QbE.driver_prefix head z /\Yal Yap z=true /\Yl z=Yl b /\clock z=clock b.
Proof.
intros C Drive Hit Done Run Epi Arm.
destruct(Yc3N head mid C Hit)as(x & Past & On & Sel).
set(z:=YcP(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YU,dec_clock x)=(None,z)).
{ unfold z.
change YU with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ygf Ybv)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(Ygf,?st)]=>change(evaluate(Ygf,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
assert(Guard:eval z Yap=eval x Yap).
{ pose proof(YajK(strlit "go")Ygf eq_refl _ _ _ Sel Logic.I)as K.
pose proof(YajK(strlit "go")Qep.epilogue_call eq_refl _ _ _ Epi Logic.I)as Ke.
pose proof(YajK(strlit "go")YfB eq_refl _ _ _ Arm Logic.I)as Ka.
unfold z;cbn[Yap eval];unfold YcP;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
rewrite Ka,Ke,K;cbn[Ya2 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(prefix_next head x z Past On Step)as Next.
exists z;split;[exact Next|split;[|split;reflexivity]].
destruct(YaQ YI driver head)as(k & Work).
destruct(YaDW _ _ _ _ Drive Work)as(fin & j & Trace & _).
destruct(YeSC head fin z j Trace Next)as(cost & Rest).
inversion Rest;subst;try assumption.
destruct(YeF x On)as(w & G & Pos & _).
match goal with H:eval _ Yap=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.
End QckA.

Module QcvA.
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
Import QckA QbDo Qr2 Qazo Qpx Qtj Qpa QdA Qas Qh8 Qep QU Qfq Qcz QiR QLE Qa1 Qbj QbE Qa5 QaQ QbS QJ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.

Let Live:=YgG(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition YbOC(start:state 64 F) (x y:state 64 F):Prop:=
forall ep,evaluate(Qep.epilogue_call,x)=(None,ep) ->
(G ep ->Live ep ->YjD x ep ->eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv x YfB ep ->evaluate(YfB,ep)=(None,y) ->
YbL start y ->
(exists next,QbE.driver_prefix head next /\Yal Yap next=true /\
Yl next=Yl y /\clock next=clock y /\
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)next) ->
forall en,Yl en=Yl ep ->reached YfB ep Qcz.finish_body en ->G en ->Live en ->YjD x en ->
(forall z rv,evaluate(Qcz.finish_body,en)=(Some(panSem.Return rv),z) ->Yl y=Yl z ->
Yc80 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y) /\
(forall z exn,evaluate(Qcz.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->
YaVq en \/Yc80 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y)).

Theorem YgW8 start x y last rv lower:
code head=Yi ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head Ybv x ->Ya x(strlit "done")(n2w 1) ->
evaluate(Ybv,x)=(None,y) ->lower<=clock last ->
(forall pre,QbE.driver_prefix head pre ->Yal Yap pre=true ->lower<=clock pre ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre /\YbL start pre) ->
YbOC start x y ->
Ye6m head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros C Run Hit Done Body Time Prefixes Sites ep Epi Ge Le Prot Kind At Arm.
destruct(Yh03 head x y ep last rv C Run Hit Done Body Epi Arm)as(z & Trace & On & Eq & T).
pose proof(YdbP head z lower ltac:(rewrite Run;exact Time)Trace On)as Strict.
destruct(Prefixes z Trace On ltac:(lia))as(Sep & Bank).
pose proof(Ytk start z y(eq_sym Eq)ltac:(lia)Bank)as By.
split.
- destruct By as(ev & rec & tail & root & stack & X & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exists ev,rec;exact(conj Fr(conj(Ycz y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;auto.
Qed.
End Finish.
End QcvA.

Module QcvB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakg Qj2 QdA QxM QbM Qew QT Qah Qau Qb8 Qan QaK Qbj QaE QbQ Qc6 Qqd QbE Qa5 QQ QaQ Qbp Qab Qai QcL QcO QJ QaW Qac Qni Qaa QN QB8 QG QawQ QCo Qad Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.


Import QaDT QbJ3 Qazo Qpx QcvA QnJ Qfq QbS QbDo.
Theorem YeEC input ctxt s0 k sys head s t lower v hp bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->
Yo s hp ->w2n hp<=w2n Yy ->Yce s ->Yl4 s v ->
eval s Yan=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) ->
Yce t /\
(forall key,List.In key Yie ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) /\
(forall key,List.In key Qakg.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n YF<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start main M U P Root Path At Time Prefixes H Lim(child & r & Fr & Lo & Gap & E' & R' & _)Kind Fetch Call.
pose proof(Yad guestAst _ s0 D)as Base.
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Prefixes)as(Arena & _ & rt & stack & ev & rec & tail & l & _ & (X & _) & _ & Buf).
pose proof(proj1 X)as(E & R & _);unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yadz input ctxt s0 k s t v ev rec hp D Site Kind(YQB start s M Base Site)
Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St & Keys & W).
destruct memory_route_keys as(KT & KF & KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+ exact(Keys key I).
+ exact(Yao _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+ exact(Yao _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- split;[exact(Yao _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 Ms)KT _ _ Call)|].
exact(conj(YQp s t _ Ms Fetch(YdGf s v Kind)Call)W).
Qed.

Import Qpa Qtj Qr2.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).

Theorem YgW6 start x y z:
QbE.driver_prefix head z ->Yal Yap z=true ->
Yl y=Yl z ->clock y=clock z ->
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z ->
YbL start z ->
YbOC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ->
Ye6m head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros Trace On Eq T Sep Bank Sites ep Epi Ge Le Prot Kind At Arm.
pose proof(Ytk start z y Eq ltac:(lia)Bank)as By.
split.
- destruct By as(ev & rec & tail & root & stack & X & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exists ev,rec;exact(conj Fr(conj(Ycz y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;exact(conj Trace(conj On(conj(eq_sym Eq)(conj(eq_sym T)Sep)))).
Qed.
End Finish.
End QcvB.

Module QdCk.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Q4u QaAl Qkh Qaa3 QhC QaBY QbOU QJ3 Qtj QbYd QeD QbOV QbYi QbrB Qpa QajX QCE Qas QY QT Qke Qan Qp7 QZ Qaj Qm4 QaD Qhk QaV Qp1 QdN Qeg QQ QtA Qa6 QbS Qgf Qab Qai QchW QJ QaW Qaa QN QkW QG QBl Qeu QdZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem Ykwd input ctxt s0 k sys h t r lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Rows:=fun x:state 64 HostMemory=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
Ycv bs tx msg fence first h target ->YbT h tx ->
let P:=fun s=>G s /\Rows s /\YeG h s bs tx msg fence first /\
rj_inv h ev rec tail l bs tx msg fence first s /\
Yee s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start builder G Rows main body Sys At U V Time Sponge Nib OriginHead Order PL B After O BA LowDir N Lim C Target TK Fields P Live Run End.
assert(Floor:w2n YF<=w2n bs)by lia.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(_ & _ & _ & J0 & Ix0 & _).
refine(YaD3 body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_ & _ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Gx & Rows0 & Rec & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y F Gx)|].
split;[exact(YcK x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After F Rows0)|].
split;[exact(Yt6 h x y _ _ _ _ _ F Rec)|].
exact(conj(Yi0 x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(Yjw x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(Yix x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Gx & Rows0 & Rec & J & Ix & a & b & L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(Ysx stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split;[exact(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y
Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(Ye94 stmt x y fuel o Check Mx Call Flow)Words Gx)|].
split;[exact(Yahz stmt x y ev rec fuel o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Check Mx Fr St Call Flow B After Rows0)|].
split;[exact(YaDB stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(YsC x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(Yqa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid & Fee & Eq)Key(Gx & Rows0 & Rec & J & Ix & a & b & L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
destruct TK as[Sep|TK].
{ assert(Mode:YdQ en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(YbbC input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v
D M Sys Visit U V Gx PL B ltac:(lia)O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))|].
split;[exact(YavV input ctxt s0 k en z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor B After target Kp Kb Key Rows0)|].
destruct(Y4R input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg & High).
split;[exact(YpL h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(Yaiy input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I & Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:YbT en tx).
{ apply(Yhg h en tx Fields).
intros spec I;pose proof(YBv spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ysx Ytv h mid ev rec 2%nat None eq_refl
(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YQl h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YkJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(YaDJ input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)
as(Iz & Linked & _ & Protected & Pass & Marks & Words).
pose proof(YbMA en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split.
{ refine(proj1(YbOl input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target v
D M Sys Visit U V Gx _ PL B After O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))).
destruct Rows0 as(prior & (rn & State) & Bound);exists prior;split;[exists rn,items;exact State|exact Bound]. }
split;[exact(Yb85 input ctxt s0 k lower sys en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items target v
D M Sys Visit U V Rows0 B After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(YpL h en z _ _ _ _ _ Rec _);intros owns Own;exists owns;exact(conj(Pass owns Own)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End QdCk.

Module Qc4m.
Import Qlj.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qkh Qaa3 Qqx Qbib QiF Qtj Q4v QeD Qpa QaGY QdCk QCE Qas QY QT Qke Qan QuV Qp7 QaK QaE Qm4 QuH QaD Qpb Qeg QQ QaQ Qab Qai QcO Qcf QJ Qaa QN QG Qeu QdZ.
Import QaDT QaSC.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem Yft6 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
eval s Yan=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->
G s ->Live s ->Yek bs tx msg fence first s ->G t /\Yce t /\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low Fetch Call Before(prior & (rn & items & State) & Floor)Ready.
pose proof(YjS input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(_ & _ & root & stack & ev & rec & tail & l & N & X & C & _).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(proj1 Ready ev E)as(cm & target & Ptr & Tgt & Key & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Keep:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y[Eq|(Mx & Dm & Byte & Keys & Idx)]Words Gx.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\G t /\Ya0 t ev rec).
2:{ destruct Result as((next & (count & End) & Bound) & Gt & StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(Y6d G Keep main sys s t ev rec 71 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
(or_introl eq_refl)Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y result Visit Eq Run Good.
pose proof(f_equal(@memory 64 _)Eq:memory h=memory s)as Mem.
assert(RegH:YeG s h bs tx msg fence first).
{ refine(Yt6 s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:YbT h tx).
{ apply(Yhg s h tx(proj2(proj1(proj2 Before))));intros;unfold Yj;now rewrite Mem. }
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq
(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(Yi0 s h h root stack ev rec tail l bs tx msg fence first N Eq
(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
assert(Id:YeG h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(Ykwd input ctxt s0 k sys h y result lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items
D Sys Visit U P Time Sponge Nib OriginHead Order PL B After O BA Low N Lim ltac:(unfold Yj;rewrite Mem;exact Ptr)
ltac:(unfold Yj;rewrite Mem;exact Tgt) (Yk7 bs tx msg fence first s h target RegH Key)FieldsH
(conj Gh(conj Rh(conj Id(conj J(conj(proj2(Yjw s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))))))))))Run Good)
as(Gy & Ry & _ & Jy & _).
exact(conj Ry(conj Gy(proj1(proj1(proj1 Jy))))).
Qed.
End Qc4m.

Module QdCl.
Import Qcs Qdj.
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
Import Qig QcH QIQ Qf3 Qb3J Qb3K QMx Qb3L QbKo Qa62 QR1 Qax5 Qca1 QakG Qamx QaIu QY QT Qj7 Qan QZ Qbg QaE Qaj QbK QQ Qab Qai QJ QaW Qcn Qac Qag Qaa QN QdY QG Qj3.
Import QST QbO0 QbO1 Qcjx QbO2 QbpI Qvg Qaht QazL Qas QaD Qad Qae.
Import QcJq QcJr Qc2U QcJs Qtj Qpa Qa8B QdZ Q1H QbM Qew Qah.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YmC pre x bs tx msg fence first).


Local Abbreviation Ready:=(YwT pre bs pl rows n bo arr tx log builder msg fence first).


Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YmK origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Lemma Yj2N head cell dir floor packet stop parent sys input ctxt s0 k lower(en t:S)rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n pl ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->
Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->
lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->
Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YWx pre en bs tx msg fence first ->YaI7 en t rec ->
memaddrs t=memaddrs en ->be t=be en ->
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped pre ->G pre ->YD origin parent ->Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->YZz start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows
(entry & final & child & cr & cm & out & At & Run & End & Ev & Cur & Fr & Lo & Gap &
_ & _ & Ptr & Mode & Args & Keys & Older & Globals)Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(Yn _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(Yn _ _ _ _ _ _ Root At)as R.
pose proof(YeD input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).

refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final t
(YP _ _ _ _ Run Mi) (eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))_ _ _ _).
{ intros;now rewrite(f_equal snd End:globals t=globals final). }
{ now rewrite(f_equal snd End:globals t=globals final). }
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
refine(YgAQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaN _ _ _ _ Pro))as TimeP.
destruct(YaYJ pre bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:YD p child)by(change(YD(Yl p)child);now rewrite E).
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).

assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp & old & fresh & warm & Ptr0 & Al & Lim & _).
assert(H:Yo entry hp).
{ unfold Yo;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(Ya1y origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al
(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(Gp:G p).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E).
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre entry Mpre
(eq_trans Di Dom) (eq_trans Bi Byte)_ _ _ Gpre).
- intros key I0;rewrite(Keys key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- assert(Check:forallb(Qah.entry_ok(Yae true)YgW)(functions guestAst)=true)
by(vm_compute;reflexivity).
assert(K:keeps_key(Yae true)YgW Ybm=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _ Check _ _ _ _(proj1 Me)K At)),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a Bound;rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(Ygz1 pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first head cell dir floor packet stop parent sys
input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(proj2(YgAp pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Before After FP FB(conj Seed Gp)Body Flow TimeP _
(Ygzy pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit A Fr Low Front Input PL Before After ltac:(lia)ltac:(lia)BA FB))).
- change(YgE(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(YYs input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj1(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End QdCl.

Module QdCm.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbpD QbwN QXH QaeS Q8v QWp Qcbw QSD QeD QKJ QaEJ QaEf Qvg Q8y Qa4m Qas Qxq QT Qfq Qb8 Qan Qap Qbu QaE Qgx QbQ QWz QaD QaV Qbr Qkl QaM QQ Qa6 Qai QcO QJ QaW Qac Qag Qaa QN QG Qaz Qj3 Qaw Qa7.
Import Qtj QbTC Qpa QbM Qew Qah QcJn Q1H QbPg QdZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Yj2H head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:
let f0:=Yaz op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(op=241 \/op=242) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->Ycx bs tx msg fence first s ev ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
(forall pre u en mid val,
evaluate(before_mark YbU(Yh f0),h)=(None,pre) ->
(exists target,caller_path YbU target u(Yh f0)h) ->
Yx pre=Yx u ->r=Some(panSem.Return val) ->
reached(Yh f0)h Ybm en ->YD en ev ->Yx en=Yx u ->
evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->
YDt u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->G mid) ->
G t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre /\Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YePl s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Closed:forallb(Qah.entry_ok(Yae true)YgW)(functions guestAst)=true)
by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(before_mark YbU(Yh f0),h)=(result,pre) ->YaU result ->Live ev rec(ev+n2w 112)%w pre ->G pre ->Yrj pre t ev ->
G t /\Yce t).
{ intros pre result Pre Fl((Watch & _) & _)L Tail.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split.
{ refine(YbNJ head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(YP _ _ _ _ Pre Mh)L Path _).
assert(K1:keeps_key(Yae true)YgW(Yh f0)=true)
by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(Yae true)YgW(before_mark YbU(Yh f0))=true)
by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
exact(eq_trans(Yao _ _ Closed(Yh f0,h)(proj1 Mh)K1 _ _ Exec)
(eq_sym(Yao _ _ Closed(before_mark YbU(Yh f0),h)(proj1 Mh)K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Yard h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))
as[(ex & Early & _)|(target & pre & u & last & Cut & Run & Data & Path & At & Bind & Exit & _)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L & Q).
destruct(Reject t _ Early eq_refl LiveP(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t Q)(YWC t ev))as(R & S0);auto. }
destruct(Prefix pre None Run I)as(LiveP & Record & L & Q).
pose proof(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(Yrj pre t ev))as[Tail|No].
{ destruct(Reject pre None Run I LiveP Gpre Tail)as(R & S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(Yn _ _ _ _ _ _ Hit Here)as A.
refine(YvP input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys A)_).
pose proof(YaN _ _ _ _ A)as T.
destruct(evaluate(Ybm,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YaVG f0 h t r ev Kind Mh Shape Arenas
(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))
as(p0 & u0 & R0 & Path0 & Data0 & (en & mid & val & Eq & Reach & Act & E & Call & Back & Args) & _).
rewrite Run in R0;injection R0 as <-.
split;[|rewrite Eq;intros;discriminate].
exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t Back
(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End QdCm.

Module Qc4n.
Import Qlj.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcH QjB QaG0 Qqx Qbxb Q8L Qh0 QauF QXH Qbxc Q5W QiF QbwM QvN Qbrz QWp QarQ QMx Qcvi QSD QbpC Qaw8 QayA Q4v QbTm QR1 QakG QblJ QaIP Q8u Qvg QaMZ Quw QDP Qas QT Qb8 Qan Qp7 QaK Qbg Qcc QaE Qgx QuH QaD Qpb Qbr Qkl QQ QaQ Qbp Qab Qai QJ QaW Qcn Qac Qag Qaa QN QdY QG Qaz Qj3 Qaw.
Import Qaht Q1H Qf3.
Import Qcjy QST.
Import QdCl QdCm Qcbs Qa8B Qtj QdZ.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem Ygzt cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->YZz start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (Target0 & Marks & _)
Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeD6 head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Yj2H s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout Init Seed Target SP Nib(YjS input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target & PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact E).
assert(Flow:YaU(@None(result 64)))by exact Logic.I.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaQK s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YaJX s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaI4 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YaJY s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ AtEn))as Clock.
assert(Aen:Y7 en).
{ refine(YvP input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yei pre en ev rec Same Stack)as St.
pose proof(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X)))))as Log.

assert(PreChain:YaK pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables & Journal).
pose proof(YXZ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:Yzd en).
{ refine(Y1b _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YWw h pre u ev(Yaz op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ybw2 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YYh h pre u en ev(Yaz op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

assert(BaseLow:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YF)with 2701132496 in Floor;lia).
assert(Initial:YmK s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(Ybh7 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
exact(Yj2N pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys
input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt
(YP _ _ _ _ Exec Mh)Gpre E Good L0 PL BO BA FL Nib(YjS input ctxt s0 k sys driver head D Root Path) (ex_intro _ driver Path)Inp FP FB).
Qed.
End Qc4n.

Module Qc4o.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QXH QaeS QWp QSD QbYD QKJ QaEJ QaEf Qbcd Qvg Q8y Qa4m Qas QT Qfq Qb8 Qan Qap QaE QbQ QCD QWz QaD QbK QaV Q4k Qbr Qkl QaM QQ QbZ QjR Qa6 Qab Qai QcO QoB QJ QaW Qac Qag QkZ Qaa QN QG Qaz Qj3 Qaw Qa7.
Import Qtj QbTC Qpa QbM Qew Qah.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YkmP head cell dir floor packet stop input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->G pre) ->
(forall pre en mid,evaluate(YdN(Yh f0),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f0)h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->G mid) ->
G t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout G Catalog Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(Yb7x s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Closed:forallb(Qah.entry_ok(Yae true)YgW)(functions guestAst)=true)
by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->Live ev rec(ev+n2w 112)%w pre ->Layout pre ->Yrj pre t ev ->
G t /\Yce t).
{ intros pre result Pre Fl((Watch & _) & _)L Tail.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split.
{ refine(YbNJ head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(YP _ _ _ _ Pre Mh) (Catalog pre result Pre Fl)Path _).
assert(K1:keeps_key(Yae true)YgW(Yh f0)=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(Yae true)YgW(YdN(Yh f0))=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(eq_trans(Yao _ _ Closed(Yh f0,h)(proj1 Mh)K1 _ _ Exec)
(eq_sym(Yao _ _ Closed(YdN(Yh f0),h)(proj1 Mh)K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(YaN _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(Yafs op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Catalog pre None Run I) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre None Run I LiveP L(YaY2 h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:G t /\Yce t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(Yacn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t _ Early eq_refl LiveP L(YWC t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya4 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre None Run I LiveP L(Ybar h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qc4o.

Module QdCn.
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
Import Qig Qcj7 Qa8B Qa6U QbOg QbXF QbGq QT QbJN Qah Qny QaSv Qan Qap Qbw QaU QaE QbjG QHp Qa6T Qbk Qnp QbOf QbOe QbOk Qb26 QbOh QbXG QbOj Qb9T QbCY Qbdo Qhn QY0 QDm Qh7 QbOd Qbga Qaf Qao QJ Qb27 QbOi QGH QHJ Qaa QN QaJO QG Qpj Qad QbU QpA.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name: List.In name Ybbf ->
name=Ybgx \/ List.In name Ya2t \/ name=YWh \/ name=YU3 \/ name=pR \/ name=mR.
Proof.
unfold Ybbf,Ybgx,Ya2t,YWh,YU3,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.

 
Import Qcu5 QCm Qih.
Theorem YiOW input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start(Yh f)s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached(Yh f)s(Yh guestFn_frame_start)head ->
YD head child -> YG child ->
w2n YF<=w2n bs ->YKG start bs ->Yho start bs ->
Yo head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->Ybwc head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Key Digits Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.Qa6T.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:Ye0 Yd6 ProofBatch0085.Qa6T.Ybr4 ProofBatch0085.Qa6T.YbnX(Yh f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & Q & InitAt & Path).
pose proof(Yc9 Yd6 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yeuj input ctxt s0 k st bs D InitAt Key Digits)as(ws & hdr & Dig & Fit & Header & Limit & Rooms).
pose proof(YN _ _ C _ _ InitAt)as Cs.
pose proof(Yn _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YFO head(w2n a)).
{ refine(YbtH _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(Yc17 head hp a(YN _ _ C _ _ Root)
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YD entry child)by(unfold YD;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:YFO handler(w2n a))by(unfold YFO;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply Yn;[exact Site|];eapply Yn;[exact Reach|].
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YKP p=true).
{ destruct p;cbn[YJ]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(Ybgf input ctxt s0 k p entry D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qhn.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybwa entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(Yn _ _ _ _ _ _ Site Reach). }
destruct(Ybi7 input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(YbtI head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:YCV entry h x pad)by(unfold YCV;rewrite G;exact RG).
assert(B:Qhn.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(Ybv9 entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YeI(Qhn.bodyof b2R)handler a).
{ refine(Ybn5 entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Ybnh name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YF<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ YaLV _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached(Qhn.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->
exists ptr,Yo z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(YbtD YaWA kzg_in entry actual als art child a(proj1 kzg_check)YbtC M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(Yboc entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(Ybvx entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(Ya5h input ctxt s0 k p entry D Caller Mark)as(_ & Layout).
exact(Ybxh entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(YbvL entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(Ya5d input ctxt s0 k p entry D Caller Mark sub z).
exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry)
(call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yam _ _(YFC _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YbuK entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold Ykl;lia. }
assert(Full:YeI(Qhn.bodyof name)handler a).
{ refine(Ybph entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YgH _ handler _ Code Full(Qhn.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.

Import Qig QaG0 Qc2T Qa8B QY QT Qah Qan QZ Qgx Qaj QbK QQ Qab Qbga Qaf QJ QbA Qaa QN QG Qj3 Qad.
Lemma YiOX input ctxt s0 k op h en t ev rec tail root stack ws hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0) (Yh(Yaz op))h ->
(op=244 \/op=250) ->
reached(Yh(Yaz op))h Ybm en ->
YaTV en t ev rec tail root stack ->
YKG(set_clock k s0)ws ->Yho(set_clock k s0)ws ->w2n YF<=w2n ws ->
Yo en hp ->w2n hp<=scratchStart ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path(entry & last & child & cr & cm & out & At & Run & Back & Active & Cur &
Fr & Lo & Gap & _ & _ & Ptr & Q & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keys & Low)
Key Digits Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(Yn _ _ _ _ _ _ Path At)as Reach.
pose proof(Yn _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeD input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).

assert(Hp:Yo entry hp)by(unfold Yo;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(YiOW input ctxt s0 k(Yaz op)h entry child ws hp a
D Site Kind Reach Active Fr Front Key Digits Hp Hi Above Below)as Keep.
assert(Link:Y8(memory entry)child 112=cm).
{ unfold Y8;unfold Yj in Ptr;rewrite Ptr;reflexivity. }
refine(Yb7w entry last child cr out a(path_mapped _ _ _ _ M Root)
Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdCn.

Module QdCo.
Import QdCn Qa5r QaMV QcJp.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qqx Qbib QauF Qbxc QiF QcJU QaQ Qbp.
Import Qma QaVm QaG0 QaVl QbpR Qug QbpA Q5W Qpx QWp QblF Qbgj QbPd QbKo Qbgk QbX7 QbrL Q4v QbDg QKJ Q8M QaIP Q8N Qave Qcbn QUK Qvg Q8y QbjT QaRc QbYz QaIQ QaMZ QdA Qas QY QT Qb8 Qan QaK Qa1 Qbg Qcc QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qkv Qai QoB QJ Qac Qag QkZ QTj Qaa QN QG Qaz Qj3 Qeu Qaw.
Import Qbxb QcJV QbKn QbGW QbzH QXH Qf3 QcH QaW Qae Qad.
Import alignment.
Import Parameters.
Import Qc4o Qcbs Qcu4 QcJe Qa8B QcJi Qtj QZ.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YkmR cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n YF<=w2n pl ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->YZz start pl ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
(forall h pre result,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(YdN(Yh(Yaz op)),h)=(result,pre) ->
YaU result ->G pre) ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (_ & Marks & _)
Layout SP(stop & Hstop & Al & Lim)G PL Input Low O BA FB Pre.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeD6 head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YkmP s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit
input ctxt s0 k sys lower h y(Yaz op)r ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) (fun pre result=>Pre h pre result Hit Eq)_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Gpre(value & Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YaYW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YaYX s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YaYx s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L))h(Yaz op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YaYF en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(eq_sym(f_equal fst Data))
(Y4I s pre ev rec tail root stack Chain N Up)))). }
pose proof(YaTW en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Yggq en mid _ Men Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:Yo en top)by(unfold Yo;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ybo6 en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
assert(Keep:forall p,w2n pl<=w2n p ->w2n p+8<=w2n top ->memory mid p=memory pre p).
{ intros p Above Below.
rewrite(f_equal fst Data:memory pre=memory en).
exact(YgB9 input ctxt s0 k op h en mid ev rec tail root stack pl top
D GlobalHit Op Reach Entry Input SP He HighTop p Above Below). }
pose proof Cache as(_ & _ & _ & ptr & _ & _ & _ & (Hptr & _ & _ & AboveTx & _ & _ & _ & FirstTop & _) & _).
unfold Yo in Hptr;rewrite Htop in Hptr;injection Hptr as <-.
pose proof(w2n_lt top).
destruct Cache as(_ & _ & _ & hpC & oldC & freshC & warmC & Runtime & _).
refine(Ye3V head pre mid top stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(YP _ _ _ _ Prefix(path_mapped _ _ _ _ M GlobalHit))Htop Hz Al(conj Growth Lim)_ _ _ Before ltac:(lia)Low O BA FB _ _(ex_intro _ hpC(ex_intro _ oldC(ex_intro _ freshC(ex_intro _ warmC Runtime))))Gpre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros;apply Keep;lia.
- intros watcha[watchEarly|(watchSmall & watchBound & watchFront & watchWork & _)].
+ destruct watchEarly as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite Yq by lia;lia.
+ destruct(proj1(YcDh input ctxt s0 k sys driver head watcha D Root Path)watchWork)as(Dig & KeyA).
rewrite(f_equal fst Data:memory pre=memory en).
exact(YiOX input ctxt s0 k op h en mid ev rec tail root stack watcha top
D GlobalHit Op Reach Entry KeyA Dig watchFront He HighTop watcha(N.le_refl _)ltac:(lia)).
Qed.
End QdCo.

Module QdCp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QbTy QbOI QaeS Qaf6 QWp QarQ QSD QaeR Qalb QaaU Qbgk QKJ Q8M QaEJ QPW QaAU QaZ6 QUK QWK QbpS Qvg Q8y QauI Qas QY QT Qkb QXl QGP Qb8 Qap QbV QbQ QaD QhE Qbr QpV QdN Qkl QQ QeV Qgf Qab Qao QJ Qac Qag QkZ QN QG Qy8 Qam QKi Qact Qaw Qa7.
Import QbPg QaV QaE Qc2X Qpa Qtj QPb.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(YvF s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Ctx:=(Yt7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yux s bs pl rows n bo arr tx log buf address msg fence first lo).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YkmO head cell dir floor packet stop start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Yaa6 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->
YbiD bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Q:=Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\Q x in
w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->
(forall site args x p ls rt v z,mapped x ->Yab x ev ->Y7 x ->
Yaw x ev rec ->YJ site(strlit "extend_memory")args ->reached QG.entry_call start site x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->G x ->G z) ->
(forall args x p ls rt v z,mapped x ->YG ev ->YD x ev ->
Yjt x bs pl rows n bo arr tx log builder msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YEg(set_locals ls(dec_clock x))ev ->G x ->G z) ->
(forall site args x p ls rt v z,
Yaw x ev rec ->Yee x bs pl rows n bo arr tx log builder msg fence first ->
YJ site(strlit "ext_code_of")args ->reached(YdN(Yh f0))h site x ->
QJ.entry_call x(strlit "ext_code_of")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
YD2 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec /\(Layout x ->Layout z)) ->
Tables s ->Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack
LayoutS Init Safe Price G0 Q0 Layout PL FL O BA FB Gs Expand Warm Lookup Seed.
pose proof(YdIJ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YbKR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R & C);split.
- intros L Input;exact(YFZ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YFY x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x /\Tables x /\Yk1 s x ev msg) ->(Links ev z /\Tables z /\Yk1 s z ev msg)).
{ intros x z(Heap & Slots & High) ((DataX & aa & ak & Linked) & Tx & Saved).
split.
2:{ split.
2:{ exact(YpA s x z ev msg Saved(YOI x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G & Dom & Byte & Low).
exact(YwU _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G & Dom & Byte & Low);exists aa,ak.
exact(Yx2 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }

destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 112)%w)in *.
assert(Cls:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Extra:=fun x=>Layout x /\Links ev x /\Tables x /\Yk1 s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx & Qx) & T);exact(conj(conj(YWA start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((Ykc s pre bs tx msg fence first ev rec a /\Extra pre) /\Yab pre ev /\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W & Lp & Rest) & Bg) & R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX & Lx0 & Other) & BgX) & Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z ->
((Ykc s z bs tx msg fence first ev rec a /\Extra z) /\Yab z ev /\Y7 z) /\record_words s z rec).
{ intros((W & T) & Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgN Yhe _ _ _ _ _ _ _ _ Hit Visit Here)as(site' & Root & Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0 & Lx & Tx & Saved) & Bf & Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(Ybrk start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YP _ _ _ _ Body Mx)
(Expand site' args x p ls rt v z Mx Bf Ga(proj1(proj2 Wa0))Hc Root Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(YpK s x z rec Rx(Y1T start x z site' ev rec args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YVc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links & Wa & Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y1G _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low & High & TableZ).
exact(conj TableZ(YpA s x z ev msg Saved(conj Low High))).
- exact(proj2(YEE start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap
(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }

assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymf in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:Yeu f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',
YJ q(strlit "ext_code_of")args' ->reached(YdN(Yh f0))h q y ->
Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec /\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YD2 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YbwK s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa & St & _) & _ & (Ix & _) & _) & _).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[-> _];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+ assert(Key:YEg(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yi7 opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode & Op & Fn0).
assert(Site:site=delegated_warm /\args=[Var Local(strlit "code_address")]).
{ rewrite <-Fn0 in Visit.
refine(YaQ3 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Ygx opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y4r x ev ls Fr(proj2(proj2 I0))).
exact(YbkX opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr
(YIR bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga).
destruct(Y2i s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After
(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz & Dz & Lz) & Bg).
pose proof Key as(addr & Arg & _).
destruct(Yag0 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low & High & TableZ).
apply Join.
3:{ split;[exact(YcdF start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _
Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key(proj1 Lx0))|].
exact(SeedQ z(YP _ _ _ _ Body Mx)
(Warm args x p ls rt val z Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Enter Body Key(HereQ x(proj2 Lx0)))). }
2:{ exact(YpK s x z rec Rx(YPK x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YpA s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.

+ pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yiu,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Path:reached(YdN(Yh f0))h Yiu en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z /\record_words s z rec /\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YgmU en z val(fun y=>Live ev rec a y /\record_words s y rec /\Layout y)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
* intros u y E D B(Lu & Ru & Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _(proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(YWA start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
* intros u y Mu My Fresh(Lu & Ru & Su);split.
-- exact(Yakx s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YcnF start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh(proj1 Su))|
exact(Yf1k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop start u y address lo kb Mu My Fresh PL Before ltac:(lia)FL O BA FB(proj1 Su) (proj2 Su))]].
destruct Fresh as(_ & _ & _ & _ & Hi).
exact(YpK s u y rec Ru(YPK u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
* intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yiu en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path
(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly & Kp & Pass).
exact(conj Ly(conj(YpK s x y rec Rx Kp)(Pass(conj(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(proj1 Lx0)) (ShiftQ x en(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) (proj2 Lx0)))))).
+ destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz & Kp & Pass).
exact(Join Lz(YpK s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+ refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+ split;[exact(conj(YiR start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)(SeedQ h Mh(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(YwU _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YAR s h H));split;auto|].
exact(YMF s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End QdCp.

Module QdCq.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QSD Qbgk QcJj QcuU Qap QbQ Qbr Qkl Qac Qaw.
Import QWp QKJ Q8M QbTj Qvg Q8y Qas QT Qkb Qb8 Qan Qaj QaD QyH QQ Qa6 Qgf Qab Qai Qao QJ QaW QkZ Qaa QN QG Qaz Qam.
Import Qpa Qtj QdCp QcJl QcJm Qc2Y QbPg QdZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma YkmQ head cell dir floor packet stop input ctxt s0 k sys lower h pre f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(YdN(Yh f0),h)=(r,pre) ->YaU r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed SP Nib OriginHead PL O BA Low FB Gs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ya7H s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
assert(Q:Yase head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ refine(proj2(proj2(proj2(YkmO s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet stop start h pre f0 r ev rec kb Kind(Yn _ _ _ _ _ _ Sys Hit)H Exec Flow
Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing PL Low O BA FB Gs _ _ _ Seed)))).
- intros site args x p ls rt v z Map Bf Ga Sx Here Path.
exact(Ye62 head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt v
(proj1 M)Path Here Map Fr Gap Sx Bf Ga).
- intros args x p ls rt v z.
exact(Ye7e head x z ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop
Before Low ltac:(lia)ltac:(lia)).
- intros site args x p ls rt v z Sx Handles Here At Enter Run Key.
destruct(YeX2 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first
D Sys Hit U P Time Sponge Order Before KeyGap After Gap Sx Handles Here At Enter Run Key)as(Rec & Pass).
split;[exact Rec|intros(Lay & Cat);split;[exact(Pass Lay)|]].
destruct Key as(target & Addr & Mode).
set(en:=set_locals ls(dec_clock x))in *.
destruct(YgN Yhe _ _ _ _ _ _ _ _ Hit At Here)as(site' & Visit & There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as Map.
pose proof Enter as(vs & _ & Found & _).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }

pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM & C & Idx).
pose proof(YaN _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.

apply(YbKR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(YP _ _ _ _ Run Map)).
exact(YfV0 input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target
D Sys Path U P ltac:(lia)Sponge KeyGap After SP Nib OriginHead PL O BA Low
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl
(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))
RM C Idx Order Addr Mode Run). }
exact(YaPN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q).
Qed.
End Loss.
End QdCq.

Module Qc4p.
Import Qlj.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qqx Qbib QauF Qbxc QiF QcJU QaQ Qbp.
Import Qma QaVm QaG0 QaVl QbpR Qug QbpA Q5W Qpx QWp QblF Qbgj QbPd QbKo Qbgk QbX7 QbrL Q4v QbDg QKJ Q8M QaIP Q8N Qave Qcbn QUK Qvg Q8y QbjT QaRc QbYz QaIQ QaMZ QdA Qas QY QT Qb8 Qan QaK Qa1 Qbg Qcc QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qkv Qai QoB QJ Qac Qag QkZ QTj Qaa QN QG Qaz Qj3 Qeu Qaw.
Import Qbxb QcJV QbKn QbGW QbzH QXH Qf3 QcH QaW Qae Qad.
Import alignment.
Import Parameters.
Import Qc4o Qcbs Qcu4 QcJe Qa8B QcJi Qtj QZ.
Import QdCo QdCq QdZ.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgJC cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n YF<=w2n pl ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in
w2n pl+64<=w2n bs ->YZz start pl ->
w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->
Ya9 start pl ->G s ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read
Layout SP Heap G PL Input Low O BA FB Nib Gs.
refine(YkmR cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP Heap PL Input Low O BA FB _).
destruct Orders as(_ & Fields);destruct Read as(_ & Marks & _).
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.


pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
intros h pre result Hit Eq Run Flow.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
exact(YkmQ s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower h pre(Yaz op)result ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))SP Nib(YjS input ctxt s0 k sys driver head D Root Path)PL O BA Low FB Gs).
Qed.
End Qc4p.

Module Qc4q.
Import Qcs Qdj.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import alignment.
Import QaUD QbGX Qbun Qa5y Qbrw Q0F QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht Q5W QFO QbKw QbjQ QeD QaEJ Qvg Qas QY QT QU Qau Qia Qb8 Qqa Qan QaK QZ QbF Qap Qcc QaE Qgx QaD QaV QawO QbY Qbr QQ Qa6 QbS Qbp Qab Qai QcO QJ Qac Qaa QN QdY QG Qaz Qjp.
Import Qtj Qckb Qckc QcJw Qcu7 Qckd Qcke Qcu8 Qcu9 Qckf QcJx QbTC Qah QbM Qew QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YfJD head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n YF<=w2n pl ->
w2n bo+72<=w2n fence ->Yelo head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YekR head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YekR.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail & root & stack & Chain & Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(Ycj9 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YelJ s bs pl rows n bo arr tx log buf address msg fence first lo
head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh0.
assert(Closed:forallb(Qah.entry_ok(Yae true)YgW)(functions guestAst)=true)
by(vm_compute;reflexivity).
assert(Ck:keeps_key(Yae true)YgW(creation_body second)=true)
by(destruct second;vm_compute;reflexivity).
assert(Index:forall q v,reached(creation_body second)h q v ->
FLOOKUP(globals y)(Yae true)=FLOOKUP(globals v)(Yae true)).
{ intros q v Reach;exact(eq_trans(Yao _ _ Closed(creation_body second,h) (proj1 Mh0)Ck _ _ Run)
(eq_sym(proj2(Yam _ _ Closed _ _ _ _(proj1 Mh0)Ck Reach)))). }
pose proof(Yn _ _ _ _ _ _ At0 Post)as ToPost.
destruct(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
destruct(YcUI _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(YbNJ head _ y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Mp Gpost Back(Index _ _ ToPost))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YaT9 h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).
pose proof(YeVM s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(YeVQ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YgK8 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Gv & ToV & Rec & Handles & Reject & Path & _)|Deploy].
{ assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(YbNJ head v y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
(path_mapped _ _ _ _ Mp ToV)Gv Back(Index _ _(Yn _ _ _ _ _ _ ToPost ToV)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(YeVN s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YeVO s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YeVP s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YgK3 s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)
as(hit & entry & after & stop & sender & Gaft & _ & LiveU & Band & Slots & Held & Tables & St & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Ya24 after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(YcLK after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy & Back).
split;[exact(YbNJ head after y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit
Ma Gaft Back(Index _ _(Yn _ _ _ _ _ _ ToPost NextA)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(YaUi prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(Ya3p _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Gaft).
+ intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YQE _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(YaUv _ _ _(proj1 Me)_ _ Caller).
* unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(Yo4 s after ev rec _ _(proj2(proj2 Chain)) (proj1(Ypi _ _ _ _ _ Nest))_).
intros q0([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End Qc4q.

Module Qc4r.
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
Import QckA QbDo Qr2 Qazo Qpx Qtj Qpa QdA Qas Qh8 Qep QU Qfq Qcz QiR QLE Qa1 Qbj QbE Qa5 QaQ QbS QJ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QcvA Q4v QbGC Qazm Qafz Qcj Qcc QaE QY.
Import QbYO Qvg.
Section Finish.
Local Abbreviation F:=HostMemory.HostMemory.
Context(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.

Let Live:=YgG(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition YgWD(start:state 64 F) (x y:state 64 F):Prop:=
forall ep,evaluate(Qep.epilogue_call,x)=(None,ep) ->
(G ep ->Live ep ->YjD x ep ->eval ep Yky=Some(ValWord(n2w 0)) ->reached Ybv x YfB ep ->evaluate(YfB,ep)=(None,y) ->
YbL start y ->
(exists next,QbE.driver_prefix head next /\Yal Yap next=true /\
Yl next=Yl y /\clock next=clock y /\
Yfk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)next) ->
forall en,Yl en=Yl ep ->reached YfB ep Qcz.finish_body en ->G en ->Live en ->YjD x en ->
forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->
Yj en rec 16=panSem.Word(n2w 2) ->
(forall z rv,evaluate(Qcz.finish_body,en)=(Some(panSem.Return rv),z) ->Yl y=Yl z ->
(G z /\Yb2R bs pl rows n bo arr tx log buf msg fence first packet address en z)) /\
(forall z exn,evaluate(Qcz.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->
YaVq en \/(G z /\Yb2R bs pl rows n bo arr tx log buf msg fence first packet address en z))).


Lemma YfK7 start x y:
Yek bs tx msg fence first x ->
YI3 x bs tx msg ->(forall ev,YD x ev ->Ybf x ev msg) ->
YgWD start x y ->
YbOC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
Proof.
intros(_ & _ & Saved & _)Reads Links Sites ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen.
specialize(Sites ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen).
assert(Parent:parent_fields bs tx msg fence first x).
{ refine(conj Reads(conj Links _)).
intros child rec parent prev kind message rest Chain Link Ty.
exact(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)%list(conj Chain(or_introl eq_refl))))))). }
split.
- intros z rv R Z;right;right;split;[exact Parent|].
intros rec K V;exact(proj1(Sites rec K V)z rv R Z).
- intros z exn R;destruct(classic(YaVq en))as[Room|No];[now left|].
right;right;right;split;[exact Parent|].
intros rec K V;destruct(proj2(Sites rec K V)z exn R)as[Room|Post];[contradiction|exact Post].
Qed.

Lemma YfK6 start kb x y:
YfaS start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ->
YgWD start x y.
Proof.
intros Exit ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen rec K V.
specialize(Exit ep en).
assert(Post:forall z result,((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->G z /\Live z).
{ intros z result Flow Run.
destruct(Exit z result Epi Kind At Arm Eq Hit Flow Run rec K V)as((ws & item & items & _ & _ & _ & _ & _ & _ & prior & (rn & State) & Floor) & Gz).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
split.
- intros z rv R Z;destruct(Post z _(or_introl(ex_intro _ rv eq_refl))R)as(A & B);exact(conj A(or_introl B)).
- intros z exn R;destruct(Post z _(or_intror(ex_intro _ exn eq_refl))R)as(A & B);right;exact(conj A(or_introl B)).
Qed.

Lemma YgW7 start x y:
(forall z,QbE.driver_prefix head z ->Yal Yap z=true ->G z /\Live z) ->
YbOC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
Proof.
intros Prefix ep Epi Ge Le Prot Kind At Arm By(z & Trace & On & Eq & _)en Same Hit Gen Len Pen.
destruct(Prefix z Trace On)as(Gz & Lz).
assert(Post:G y /\Live y).
{ exact(conj(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z y(eq_sym Eq)Gz)
(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z y(eq_sym Eq)Lz)). }
split;[intros;now left|intros;right;now left].
Qed.
End Finish.
End Qc4r.

Module Qc4s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqx QaSD Qvt Qvo Q1H QiF QhR QbG4 Qho Qvp QT Qan Qbj QaD QbE Qa5 QaQ Qcy Qbp Qai QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem Ygy5 start head bs pl rows n bo arr tx log buf address msg fence first lo lower input ctxt s0 k sys cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n log+YH<=w2n tx ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n YF<=w2n bs ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yq7 head cut ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo) ->
YcuB start head cut bs pl rows n bo arr tx log buf address msg fence first lo ->
YcuO start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Decl Equal main Sys Path TimeSys U P After Before KeyGap Sponge Le EarlierAt Past Good Pack.
pose proof(Ygyy start head cut bs pl rows n bo arr tx log buf address msg fence first lo Good Pack)as Packet.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y(QbE.prefix_next head x y Prefix On Eval)Active ltac:(lia))
as(Sep & Buf & _);exact(conj Sep Buf). }
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(Ydyf(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC & pc & b & Pc & Fetch & Range & Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank |- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(Ygld input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(Yglc input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(YcSj(dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank |- *.
exact(Yf5o input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia)Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No & pc & b & Pc & Fetch & NE & NS & Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_ & Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(YpZ x(dec_clock x)Bound eq_refl))_ Bad).
Qed.
End Qc4s.

Module QcKi.
Import QxD.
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
Import list.
Import QaA QayB QaLP QaAn Qtj Qb9 Qpa QCE QaGd QaCK Qas QA6 QgW Qcj QY QT QzQ QsA Qdl FirstDirectRows Qt5 QAK Qp7 Qap QaD QD8 QQ Qa6 Qgr Qat QaC Qac QbA Qh5 QaG QN Qar Qaz Qby QDy QaO Qsz Qa4 Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Import QK8.
Lemma Yfbq {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
216<=w2n bs ->mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Ykz c t bs tx msg fence first sel.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(YSu e hp fl ev msg old fresh warm a b _ Wm Gr(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(YcK z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yj e msg 160=Word(Yv b))in Field.
pose proof Ge as(_ & (WarmOrder & _) & _).
pose proof(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Q:YIV(Yv b)(array_order(table_arrays_at b))(YcT(table_arrays_at b))
(YE bs)hp(Yas b)).
{ destruct WarmOrder as(A & B).
unfold Y8 in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yv b))in B.
left;left;rewrite Wb0;lia. }
rewrite <-Tb in T.
assert(Final:Yl(YcP c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
assert(Pre:Yb1 c e bs tx msg fence first).
{ refine(YJG c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx
(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(YhT c e _ bs tx msg fence first sel(Yaxd c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(YhT e u2 _ bs tx msg fence first sel _(YnN u2 _ bs tx msg fence first sel Final)).
intros X RX.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YhY e bs tx msg fence first base X Re RX)as Tables.

assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YbA3 e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables
(or_intror Field)Tb2 Hp Q T K V Run2)as(Post & Keep & _).
split;[exact(Yd4 u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
End QcKi.

Module QdCr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QayB QPb Qtj Qb9 QaAD Qpa QaUx QaA7 QCE Qaqw QbzI Qas QT Qa2 QsA Qt5 Qy3 Qp7 QZ Qap Qij QaD QdN QQ Qa6 Qbc Qab QhY Qao QJ QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Import QK8 QcKi.
Theorem Ylem {F} sel(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->YGd f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
G x ->R x ->
Ykz x y bs tx msg fence first sel.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold YGd in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YahP h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
apply(YhT x c y bs tx msg fence first sel(YnN x c bs tx msg fence first sel eq_refl)).
exact(Yfbq sel head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v ltac:(lia)Mx Fr Ex Sx(Yh5 x c fl ev a' b' eq_refl Car)L
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/
YdA x y(w2n kb)32 \/YdA x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YW9 x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.charge_lookup)as ->.
destruct(YI8 c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(Yaxd x y bs tx msg fence first sel _ _).
2:{ intros u High End;pose proof RM as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
destruct W as[Heap|[Key|Block]];[apply Heap;exact End|apply Key;right;lia|apply Block;right;lia]. }
refine(YJG x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
Qed.
End QdCr.

Module QcvC.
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
Import asm.
Import QaA QayB Qamw QJf QjB QaLP Qa6Q QaUw Qbpm QaAn Qtj QaV2 Qbh6 Q84 Qb9 Qpa QaRR QCE Qbt4 QaWS QaGd QaDt QbeA QbKg QahW QaQ8 QaV5 Qas QY QT QzQ QU Qbd QlY Qdl FirstDirectRows QqH Qqa Qt5 Qan Qp7 Qap Qij QaD QsK QQ Qa6 Qab Qbn Qcf QJ Qac Qh5 Qayq QN Qaq Qar Qa3 Qaz Qby QDy QHF QaxV Qad Qcd Qav Qaeo Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QdV QaA Qf8 QaUw Qa5t Qtj Qbh6 Qb9 Qpa QbeA QaV5 Qas QY QT QU QlY Qp7 QaD QQ Qa6 Qsk Qac Qh5 QN Qar Qaz QHF QaO Qad Qbm QaT Qcd.
Import QK8.
Theorem YgND {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YH<=w2n tx ->Ygi s bs key ->
G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
Ykz s t bs tx msg fence first sel.
Proof.
intros builder G R M After Ready Before Rows K Run X Rx.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YhY s bs tx msg fence first base X RM Rx)as Tables.

assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(YcxC s bs key hp H A Ready)as(tab & Slot & Target).
destruct(Yoj s t bs tab result(proj1 M)Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(YhL s en h r Entry Row)Q)). }
destruct(YaIs en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (YaaE en O tab key TargetE)T Key V Body)as(Final & Protected & _).
pose proof(Yui fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(Yd4 t bs tx msg fence first O X(fun b len P=>or_intror P)Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
exact(Protected ptr size loc(or_intror Hit)Cell).
Qed.

Theorem Ylmz {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YH<=w2n tx ->Yah bs tx ->
G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdR 24 "k",s)=(None,t) ->
Ykz s t bs tx msg fence first sel.
Proof.
intros builder G R M After Order Before Rows K Run X Rx.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YhY s bs tx msg fence first base X RM Rx)as Tables.

assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=Yv item).
set(key:=YE bs).
destruct(YkP s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YagF en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:YaLm en O tab key).
{ exact(YcbV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(YaIs en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final & Protected & _).
pose proof(Yui fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(Yd4 t bs tx msg fence first O X(fun b len P=>or_intror P)Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
exact(Protected ptr size loc(or_intror Hit)Cell).
Qed.
End QcvC.

Module QdCs.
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
Import asm.
Import QaA QayB Qamw QJf QjB QaLP Qa6Q QaUw Qbpm QaAn Qtj QaV2 Qbh6 Q84 Qb9 Qpa QaRR QCE Qbt4 QaWS QaGd QaDt QbeA QbKg QahW QaQ8 QaV5 Qas QY QT QzQ QU Qbd QlY Qdl FirstDirectRows QqH Qqa Qt5 Qan Qp7 Qap Qij QaD QsK QQ Qa6 Qab Qbn Qcf QJ Qac Qh5 Qayq QN Qaq Qar Qa3 Qaz Qby QDy QHF QaxV Qad Qcd Qav Qaeo Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QK8 QcvC QbeH.
Theorem YkwB {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n YF<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
Ykz c mid bs tx msg fence first sel /\
Ya mid(strlit "addr")addr /\Ygi mid bs addr /\YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Yb1 c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
refine(YJG c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0
(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
refine(YhT c x1 mid bs tx msg fence first sel(Yaxd c x1 _ _ _ _ _ _ Pre _)_).
{ intros a Lo _;apply U1;right;pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _);lia. }
assert(Gx:G x1).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(Ylmz sel head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcK z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).

- split.
+ destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
+ split.
{ pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yaz0 c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(Yhx c c1 bs addr eq_refl Key))as Kz.
exact(YaSj x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(Yhx z1 x1 bs addr eq_refl Kz) (YP _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
* pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YaSl head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
* refine(YaEv head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcK z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QdCs.

Module QcKj.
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
Import Qtj Qazm QaLN Qbzj Qbb Qas QT Qau QbN8 QaOF QNA Qan Qp7 Qaj QaD QQ Qcs Qab Qai QXN QJ QeR Qcm Qaa QN Qaq QG QaRN Qamo QaO Qad.
Import QY QZ QaCo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcH QaUy Qcn Qar QaR Qlj QdZ.

 
Theorem YhqY input ctxt s0 k sys s t bs pl tx msg fence first ws item lower ret
(X:word 64->N->Prop)owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->Ya9 start pl ->
Yba start ws ->YaA s ws item ->Yat X item ->
YZ s bs tx msg fence first owns ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
forall b len x,X b len ->owns b len ->w2n msg+176<=w2n b ->YA b len x ->memory t x=memory s x.
Proof.
intros D start Sys At U P SP PL Order Work(hp & H & _ & Limit & _ & Ready)Gap
(h & _ & _ & _ & Ptr & _ & _ & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)
Run Time b len x Region Own Above Cell.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck s D Sys At)as Eq.
pose proof(Order nib Nib)as Low.
pose proof Cell as(L & _).
refine(YatZ input ctxt s0 k sys s t ret nib hp x lower X D Sys At U P H Limit
(eq_trans Eq Nib)ltac:(lia)ltac:(lia)_ _ Run Time).
- exists b,len;exact(conj Region(conj Cell(Bounds b len Own))).
- refine(YFb input ctxt s0 k sys s hp ws item lower X D Sys At U P H Limit Work Ready Gap _).
rewrite Run;exact Time.
Qed.
End QcKj.

Module QcKk.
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
Import list.
Import QJf QjB Qtj Q84 QbeH QbeG Qb9 Qpa QCE Q8u QahW Qa4i QaLN QbOR Qas QT QU Qan Qp7 QaD Qlj QQ Qa6 Qab Qai QXN QfO QJ Qcn Qac Qaa QN Qa3 QG Qaz QaUy Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Import QK8 QcvC QdCs QcKj Qar.
Theorem YkwG {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n YF<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygi c bs addr ->
(forall before last,reached Yfg c Yck before ->Ya before(strlit "addr")addr ->
YbB before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Yck,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->Ykz before last bs tx msg fence first sel) ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->Ykz c t bs tx msg fence first sel.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YkwB sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & L & End & Close & Prefix & A & Km & Cm & Gm & Rm).
apply(YhT c mid t bs tx msg fence first sel Prefix).
refine(YhT mid last t bs tx msg fence first sel _(YnN last t bs tx msg fence first sel Close)).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yaey Yfg c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(YnN mid last bs tx msg fence first sel Frame).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(YaJM head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yhx mid mark bs addr Entry Km)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(YhT mid mark last bs tx msg fence first sel(YnN mid mark bs tx msg fence first sel Entry)).
apply(YhT mark marked last bs tx msg fence first sel
(YgND sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(Yhx mid mark bs addr Entry Km)Gk Rk K Write)).
apply(YhT marked before last bs tx msg fence first sel(YnN marked before bs tx msg fence first sel Next)).
refine(YhT before done_ last bs tx msg fence first sel _(YnN done_ last bs tx msg fence first sel Exit)).
pose proof(Y0b mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(YcD mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(Yhx mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcD marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(Yfg,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.

Theorem YgNb sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Ygi c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yat sel item ->Ykz c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YkwG sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
Sponge(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(YhqY input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work(proj1 Cb)Apart RX Read End b len x I Own High Cell). }
refine(YcbZ input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End X RX).
- destruct KeyOrd;lia.
- apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QcKk.

Module Qc4t.
Import QaQ5 Q8L Qlj.
Import Qcs Qdj Qar QaLN.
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
Import Qh9 Qd6 Qbe QayB QaRQ QJf QjB QaLP Qan5 Qxu QEj QPb QaVh Qtj QCm Q84 QbTf QbGP Qb9 Qpa QaGY QaUx QaKE QaIr Qb3E Qbwx QCE Q8u Qaqw Qa9C QaTb QaS8 QaSw QaS7 Qiw Qas QY QT Qah Qa2 QU QR6 Qjf Qfq QQH QaDp QaBA Qan Qp7 QaK Qap QuH QaD QacC QaV QdN QQ QbZ Qa6 QEi QeV Qv3 Qab Qai Qd7 Qcf Qaf Qc1 Qao QJ QaW Qcn Qag QaS5 Qaa Q6C QmP QN Qa3 QdO QG QBl Qaz Qby Qad QdZ Qae.
Import QK8 QdCr QcKk Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem Yld5 sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(YqB ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->Yat sel cache ->
G h ->R h ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ykz x t bs tx msg fence first sel /\G t /\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Ybw5 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top & Away)].
- exact(Ya9N h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(YbQi h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(YaRR x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
apply(YhT x c t bs tx msg fence first sel(YnN x c bs tx msg fence first sel eq_refl)).
exact(YgNb sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time Apart).
exact(Yb7T input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(Yhx x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y01=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ylee sel input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(YqB ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygi h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->Yat(YH5 pl)cache ->Yat sel cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->YhM h ev rec ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ykz h t bs tx msg fence first sel /\R t /\Ydo h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Apart Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YaK3 h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>Ykz h y bs tx msg fence first sel).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx & Gx & Rx).
split.
{ intros X RX;destruct(Hx X RX)as(RXx & Frame).
split;[|intros;rewrite(f_equal fst Eq:memory y=memory x);eapply Frame;eassumption].
refine(Yiz x y bs tx msg fence first X RXx Dom Byte _ _).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:Yk5 x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(Yx7 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(YZa(Yh guestFn_op_sload)h Q Move YLG _ M sload_checked r t
(conj(YnN h h bs tx msg fence first sel eq_refl) (conj Gh Rh))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX & Gx & Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold YLG in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YCm _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_ & Keys & LowW).
split.
{ refine(YhT h x z bs tx msg fence first sel LiveX _).
refine(Yaxd x z bs tx msg fence first sel _(fun u _ H=>LowW u H)).
intros X Tx.
pose proof Tx as(hp & _ & _ & _ & Hp & A & Lim & _).
refine(YsX x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
split.
{ refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbP 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(Yb7W head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
apply(YhT h x z bs tx msg fence first sel LiveX).
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(Yaxd x z bs tx msg fence first sel _ _).
2:{ intros u High ExHi;apply Words;right;lia. }
refine(YJG x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _).
intros u _ I _;exact(Words u I).
- apply bool_decide_spec in Ch.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(Yld5 sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))
Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh Visit Here En Body ltac:(lia))as(Keep & Rest).
exact(conj(YhT h x z bs tx msg fence first sel LiveX Keep)Rest).
+ assert(Allowed:YGd f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YcxJ head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
apply(YhT h x z bs tx msg fence first sel LiveX).
exact(Ylem sel head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx).
Qed.

Theorem YldY sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->(YKG start pl \/w2n kb+128<=w2n pl) ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
(YqB ev cm kb \/ (w2n cm+40<=scratchStart /\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->
Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ygi s bs target ->
Yba start ws ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->YjX pl bs msg cache ->Yat sel cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
Ykz s t bs tx msg fence first sel.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Apart Rows Gs Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
destruct HeadPath as(phead & AtHead).
pose proof(YjS input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YzO pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=Ykz s t bs tx msg fence first sel).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Ylu ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\Q t /\Ya0 t ev rec).
2:{ destruct Result as(Rt & Qt & St);exact(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(Y6d Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(Ycz s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
assert(Entry:Ya9M start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(Ybw5 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yac _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _(Yac _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(Ya2J _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(YaMH input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YaEi start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YaE1 start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yaum input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(Ycz s ev rec(proj1 Live))(YaE2 input ctxt s0 k sys x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(Ycz s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YaHR input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(Ylee sel input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell
(Yhx s h bs target Eq Account)Ch Sep OriginHead InputGap Apart Gh Rh Gap Stack Frames Eval Good End)
as(Reserve & Ry & Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
refine(YhT s h t bs tx msg fence first sel(YnN s h _ _ _ _ _ _ Eq)_).
refine(YhT h y t bs tx msg fence first sel Reserve _).
refine(Yaxd y t bs tx msg fence first sel _(fun u _ H=>Words u H)).
intros X RyX.

pose proof RyX as(top & _ & _ & _ & H & A & Lim & _).
refine(YsX y t bs tx msg fence first X top top RyX _).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim).
Qed.
End Qc4t.

Module QdCt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qkh QbKm Qa05 QaDB Q1H QEj QaUz Qart Qtj Q84 Q4v QbYk QbTg QblB Qto QbGJ Qbt9 Q8u Qvg Qas QT QR6 QeJ Qan QuV QatP QoU QcK QaK QaE QaD Qpb QQ QbS QqM Qai QJ QeX QaR QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Import Qab Qaa QbYx QbjZ Qc4t QaRc Qcc QhE Qp1 QjA.
Theorem Yleg input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
Yek bs tx msg fence first s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YaK s ev rec tail ->Yw0 s msg ->placeP t ev rec l ->
rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target((Res & Pack) & Clear & Capacity)Layout Chain Susp Place.
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(YaWd input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)
as((_ & Obs) & _).
assert(Keep:forall x,YdW s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(YDs s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls & Hand & Unt & Rx & Watch).
exact(Ybf5 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(YfBo s ev rec tail bs pl tx msg fence first ws cache Chain C(proj1 Prefix)Loc(Clear ev E)Susp)as CacheGap.
refine(Yb7e s t root stack ev rec tail l bs tx msg fence first hp
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))Call N Hp X C _ _ Place Obs Keep).
- intros O0 R0;exists O0;split;[|auto].
exact(YeWV input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib(or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work Prefix Sep0 Loc Rows0 Before Fetch Call O0 R0).
- intros p q I base len Seg x CellX.
destruct C as(owns & Rt & Protect).
destruct(Protect p q I base len Seg)as(Hit & Above).
exact(proj2(YldY(Yef s p)input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work Prefix Sep0 Loc(CacheGap p q I)Rows0 Before Fetch Call owns Rt)base len x Hit Seg Above CellX).
Qed.
End QdCt.

Module QcvD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qd6 Qbe Qxu QLx QEj Qbh4 QaA7 QaDt Qbgc QahW Qaqw QaGx QHj QaQ7 QY QT Qah Qa2 Qjf Qfq FirstDirectRows Qa21 Qt5 QZ Qap QFC Qij QaV Qnf QdN QQ Qa6 QEi QeV QhJ Qd7 Qao QJ Qd1 Qis QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YEu k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qbdn Qqa Qa3 Qao Qd7 QeV QaV Qaz Qby Qa6 Qh7 QJ QT QQ QaG QaO QN QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qa6V Qy3 Qap Qij QtW.


Import Qaqw QaWQ QLx Qxu QEj Qd1 Qis QaQ7 Qbe QEi Qnf Qag Qbr.

Import QHj Qjf Qgw Qfq Qd6 QZ QFC.


Import Qab QY Qaa QaGx QhE Qk5 QbQ Qet QoH QeL Qer Qam QaE QjE QdX.
Import ListNotations.
Import QaIr QcKh.
Lemma YdXV {F}(x z:state 64 F)ev rec l:
YG ev ->w2n rec+104<=w2n ev ->placeP x ev rec l /\Yab x ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,w2n rec<=w2n a ->memory z a=memory x a) ->
placeP z ev rec l /\Yab z ev.
Proof.
intros Fr Gap((Live & Pl & Cell) & Buf)Keys Words.
pose proof(Ycz x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->Yj z ev i=Yj x ev i).
{ intros i I;unfold Yj;apply Words;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(YIs x z ev rec Fr Gap Keys(fun a K=>Words a ltac:(lia))Live)|split].
+ intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+ now rewrite Same by lia.
- apply(Yio x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold Ymm in I;lia|exact Buf].
Qed.

Local Transparent Yi.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ylek {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 l r:
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yah bs tx ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
YhM h ev rec ->placeP h ev rec l /\Yab h ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
placeP t ev rec l /\Yab t ev.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Live Run Good.
destruct(YaK3 h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Run Good)as(_ & _ & Sites).
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
refine(YaAd(Yh guestFn_op_sload)h(fun x=>placeP x ev rec l /\Yab x ev)
(fun x y H _ _ W=>YcEo x y ev rec l H W)YLG _ M sload_checked r t
Live Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YLG in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Bank & Meter)En Body Flow.
split;[exact(Y1I _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex & Cur & Empty & Sx).
unfold YcE in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+ exact(Ybzc x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+ apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(Ybv4(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Flow(Yej x _ ev eq_refl Meter)).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args b ls rt(proj1 Mx)En)as(-> & Width).
exact(Ya7y(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Flow(Yej x _ ev eq_refl Meter)).
- intros x b ls rt o z At W(vs & A & L & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbP 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YcEo x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Ywn guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(Yddt x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G & _ & _ & _ & Words & _).
apply(Yddt x z ev rec l Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+ destruct(YbQh h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
apply(Yddt x z ev rec l Fr Gap W).
-- intros k In;exact(YbD k _(@Yms F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
-- exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(Sites site x At))as H.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YbQ2(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YdXV x z ev rec l Fr Gap W).
-- exact(YbM9(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YbzI(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v
Mx R' K Order(Ycz x ev rec(proj1(proj1 W)))
(YbwU(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)
Mx R' K Order(Ycz x ev rec(proj1(proj1 W)))H)Body).
Qed.
End QcvD.

Module QdCu.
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
Import QuN QLx QEj QVS QFj QaKE QaTb QaSw Qfq QaS8 QaYJ QaS7 QaIr QaA7 QT Qah QgZ QR6 Qjf QQH QaDp QaBA Qga QaK Qap Qawa QuH QacC QaV Qsg QdN QQ Qa6 Qbp Qab Qaf Qc1 QJ Qaa Q6C QN QG QgS Qaz Que Qby.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Example sload_route:exists cost,YfR(n2w 84)dispatcher=Some(cost,Some(YkV(strlit "op_sload"))).
Proof. vm_compute;eexists;reflexivity. Qed.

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
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qjf Qan Qga QaK Qm4 QaV8 Qhk QaV Qsg Qp1 QQ QbZ QbS Qbp Qab Qai QaH QCW QJ QiU Qaa QN QkW QG Qay QgS Que Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.



Import QaGx QFB Qy3 QEK FirstDirectRows QEj Qap QaG Qby Qaz QaD Qa6.

Import Qag Qac QeO QhH Qa9E QcKh QhE QbQ QBE QoH Qet Qb8 QsG Qel QY QZ.
Import QcvD Qto.
Theorem YldZ {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yah bs tx ->
let h:=set_locals FEMPTY(dec_clock(YaY s(n2w 84)))in
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->
placeP s ev rec l /\Yab s ev ->placeP t ev rec l /\Yab t ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Order h All Frames Fetch Run Init.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 84))=(r,z) ->Yaf r ->
placeP z ev rec l /\Yab z ev).
{ intros z r Step Good.
refine(Yx6(YaY s(n2w 84))z _ _ _
(fun x=>placeP x ev rec l /\Yab x ev)r sload_route
(YwS _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(YcEo x y ev rec l Eq).
- intros y o Body Flow.
exact(Ylek h y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b l o
Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Kb Lo Hi All Order Frames Live Init Body Flow). }
split.
2:{ refine(proj2(YaiS s t ev rec _ Fetch Ms Fr Gap(conj(proj1(proj1(proj1 Init)))(proj2 Init))_ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St & _) & Buf);exact(conj(proj1 St)Buf). }
set(en:=YaY s(n2w 84)).
rename Ms into M;rename Run into Call.
destruct(YaQ YI Yz s)as(kk & W).
destruct(YgY s t(n2w 84)kk(proj1 M)Fetch Call W)as(z & j & Cost & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz & Pz & Lxz);pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Lz as((Ev & Cur & Empty & _) & _ & _).
destruct(Ynl entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_ & Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yei u t ev rec(f_equal(@Yx _)End)(Y5s entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+ intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+ unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import Qai QaW QNg.

Import QjB QYI QaRQ QaAD Qcn Qac Qa3 Qao.
Import QcH Qaq.
Theorem Yjd1 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YMI start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->
eval s Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,s)=(None,t) ->
placeP s ev rec l /\Yab s ev ->placeP t ev rec l /\Yab t ev.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Run Init.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & _ & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YJf input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YTs main sys s t _ _ _ sload_route Fn Path Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 84)))).
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YbHv start h bs pl rows n bo arr tx log builder msg fence first ev kb a b
Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(YaMH input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YaEi start _ rec lower M Base
(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YaE1 start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>Yaum input ctxt s0 k x(w2n rec)D
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(Ycz s ev rec(proj1 Live))(YaE2 input ctxt s0 k sys x z sp lower v bs(w2n rec)
D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End
(Ycz s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YaHR input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
refine(YldZ s t ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l
Ms Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Order _ Frames Fetch Run Init).
intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))).
Qed.
End QdCu.

Module QdCv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qkh QbKm Qa05 QaDB Q1H QEj QaUz Qart Qtj Q84 Q4v QbYk QbTg QblB Qto QbGJ Qbt9 Q8u Qvg Qas QT QR6 QeJ Qan QuV QatP QoU QcK QaK QaE QaD Qpb QQ QbS QqM Qai QJ QeX QaR QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Import Qaa QbYx QbjZ Qc4t QaRc Qcc QhE Qp1 QjA.
Import Qp7 QdCt QbQ QdCu Qab.
Theorem Yleh input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
YdU s ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->(exists p,reached main sys p head) ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
Yek bs tx msg fence first s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YaK s ev rec tail ->Yw0 s msg ->Yab s ev ->
(rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev) /\
forall items,Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->
exists kept,Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo kept /\
forall q,List.In q kept ->List.In q items.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint
Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Buf.
pose proof Joint as(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _).
pose proof Layout as(ws & cache & initial & Work & PW & Placed & Loc & Prefix & Sep0 & Rows0).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & _).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.

destruct(Yjd1 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l
D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call
(conj(conj(proj1 X)(proj2(proj2 X)))Buf))as(Place & BufT).
split.
- split;[|exact BufT].
exact(Yleg input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Site Time N X C Copy Joint Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Place).
- intros old Rold.
destruct(YafV s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial old Rows0 Rold)as(items & Rows & Both).
assert(Sep:Ygj bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row & Hit & S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
destruct(YcxI input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(_ & _ & RowsT & _).
exists items;exact(conj RowsT(fun q I=>proj2(Both q I))).
Qed.
End QdCv.

Module QdCw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qqx QiF Qpx QnJ Q4v Qbue Qb3T Qb3V Qb3U QbJW Qvg Q8y QdA Qas QY QT Qan QaK Qdi Qa1 Qbj Qca Qak QaE QbQ Qaj Qc6 QuH QbE Qa5 QQ QaQ Qcy Qab Qai QaH Qor QJ Qac Qaa QN QG Qay Qeu.
Import QcjY Qc4j QhR QbS8 QR6 Qau QCE QaD QaO.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import Ast.
Import ListNotations.

Import Qkv Qaz QdCv Qc2t Qtj Qpa Q1H QaIM QhR Q4v QaRc QbYO Qpb QdZ.
Lemma Ylef input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->Ya9 start pl ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
lower<=edge ->edge<clock x ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->
Yq7 head edge ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Yek bs tx msg fence first x ->Yfj x bs pl rows n bo arr tx log buf address msg fence first lo ->
(1<clock x -> Yw0 x msg) ->Yln x ->
FLOOKUP(globals x)Yd2=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 84)) ->
Head y /\YbL start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_ & _ & Joint).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Ye7U input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
assert(Nonzero:clock en<>0).
{ intro Zero;pose proof Call as E.
rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
change(extra.OPT_MMAP(eval en) [])with(@Some(list(panSem.v 64)) [])in E.
cbn[option.OPTION_BIND]in E.
lazymatch type of E with context[lookup_code ?c ?f ?vs]=>destruct(lookup_code c f vs)as[[? [? ?]]|];[rewrite Zero in E|];discriminate E end. }
change(clock x-1<>0)in Nonzero;specialize(Clear ltac:(lia)).
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.


pose proof(Yad guestAst _ s0 D)as Base.
assert(FromHead:reached driver head Yz en).
{ refine(YlC _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(YoT bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(YmY bs tx msg fence first x en eq_refl Targets)as Ready.
destruct(Yleh input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l
D M Base U P Sys Here TimeSys N(proj1 J) (proj1(proj2 J)) (proj1(YpZ x en Meter eq_refl))Je
SP Nib(ex_intro _ driver Path)PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key Ready
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)
Len(conj(proj1 Cs)(conj(proj1(proj2 Cs))(Yim(dec_clock x)en ev rec((ev,rec)::tail)eq_refl(proj2(proj2 Cs))))) (Yccj x en msg eq_refl Clear)Buf)as(Post & Rows).
split;[exact Post|split;[|now right]].
refine(Yg74 input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key ltac:(lia)Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
Qed.
End QdCw.
