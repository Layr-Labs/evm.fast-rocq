From Candidate Require Import ProofBatch0040 ProofBatch0054 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0002 ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0032 ProofBatch0018 ProofBatch0046 ProofBatch0035 ProofBatch0003 ProofBatch0013 ProofBatch0037 ProofBatch0011 ProofBatch0025 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0051 ProofBatch0044 ProofBatch0055 ProofBatch0005 ProofBatch0077 ProofBatch0056 ProofBatch0041 ProofBatch0057 ProofBatch0081 ProofBatch0004 ProofBatch0008 ProofBatch0082 ProofBatch0065 ProofBatch0045 ProofBatch0058 ProofBatch0026 ProofBatch0073 ProofBatch0061 ProofBatch0060 ProofBatch0066 ProofBatch0059 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0010 ProofBatch0067 ProofBatch0062 ProofBatch0063 ProofBatch0064 ProofBatch0072 ProofBatch0078 ProofBatch0074 ProofBatch0070 ProofBatch0071 ProofBatch0079 ProofBatch0076 ProofBatch0075 ProofBatch0019.
From Galette.HOL.src.n_bit Require alignment words.
From Galette Require Base Classical.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE Observations SubmissionModel SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.
Module QbCL.
Import Qbl.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qhf QbY Qab Qau Qfw Qa0 Qa8 Qat QbC QaK Qbi Qbb QvW.
Lemma YfI9 {F}(s:state 64 F)hp r(bs:word 64)base len:Ybi s hp r ->YV r base len ->YU(n2w 88)(w2n bs+80-88)base len ->w2n bs+80<=w2n base.
Proof.
intros(Base&Width&Wide&Rep)Seg Sep.
destruct(YcI s hp _ _ _ _ Rep Base Wide base len Seg)as(Low&Pos&_).
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma YfIA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall row,List.In row(block_rows++[YaJ]) ->Yl t bs(record_offset row)=Yl s bs(record_offset row)) -> (forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Gl Dom Byte Fields W.
exists hp,old,fresh,warm;split;[unfold Yn;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(Yly s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away _ _ b len(YkX bs pl rows n bo arr tx log builder fence first)Seg).
pose proof(YfI9 s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End QbCL.
Module QbCM.
Import QaC Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import Qbl QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao Qbu Qbb QaK QadD Qjm QcN Qfk Qb0 QvW QbCL.
Lemma YfIB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child hp a b:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfs s hp child a b ->Ybh s child msg ->YH child ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->Yfs t hp child a b/\Ybh t child msg.
Proof.
intros G R L Fr Dom Byte Around;pose proof R as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
destruct(YdBa s bs pl rows n bo arr tx log builder msg fence first child hp a b G R(proj1 L)(proj2 L))as(A&B).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(YkX bs pl rows n bo arr tx log builder fence first)as O.
assert(P:forall r,YaS s hp r ->Yav owns r ->YaS t hp r).
{ intros r Row Sep;apply(YeU s t hp r Row Dom Byte);intros base len addr Seg(Start&End);apply Around;specialize(Sep _ _ base len O Seg);pose proof(YfI9 s hp r bs base len(proj1 Row)Seg Sep);lia. }
pose proof G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_).
assert(KeepC:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply Around;destruct Fr as(Floor&End&_);change(w2n h<=scratchStart)in Limit;change(w2n child+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(KeepM:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory s)msg off).
{ intros off Small;unfold Y8;f_equal;apply Around;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
split;[unfold Yfs;rewrite !KeepC by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybh in*;rewrite !KeepC,!KeepM by lia;exact L.
Qed.
Import QdD Qej Qcn QaG QbK.
Theorem YfIC {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall row,List.In row(block_rows++[YaJ]) ->Yl t bs(record_offset row)=Yl s bs(record_offset row)) -> (forall addr,w2n bs+80<=w2n addr ->memory t addr=memory s addr) ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr Gl Dom Byte Fields W((Ev&Cur&Empty&St) &G& (hp&Rows) &Links).
pose proof(YfIB s t _ _ _ _ _ _ _ _ _ _ _ _ ev hp a b G Rows Links Fr Dom Byte W)as(Rt&Lt).
pose proof(YfIA s t _ _ _ _ _ _ _ _ _ _ _ _ G Gl Dom Byte Fields W)as Gt.
split;[|exact(conj Gt(conj(ex_intro _ hp Rt)Lt))].
assert(Keep:forall off,off<=232 ->Yl t ev off=Yl s ev off).
{ intros off Small;unfold Yl;apply W.
destruct G as(h&_&_&_&_&_&Limit&BsF&TxF&Mf&Top&First&_);destruct Fr as(Floor&End&_).
change(w2n h<=scratchStart)in Limit;change(w2n ev+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Ya7,YF,empty_word,Yg8 in*;rewrite Gl;rewrite !Keep by lia;auto.
Qed.
End QbCM.
Module Q0J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import QZ Qaa Qff QfX QbD Qaq Qac Qaf QeU QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD QC7 QgH QadH QbCM Qtz QaT Q9c Qbw Qq0 Qbl Qdi.
Definition YfID f:=YcP f||bool_decide(f=strlit "track_ancestor_access").
Definition YfIE op:=Yxy YfID 5 op.
Example ancestor_byte_checked:YfIE(n2w 64)=true.
Proof. vm_compute;reflexivity. Qed.
Section AncestorDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qau.table_instance.
Let P:=fun x:state 64 F=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Lemma YfIF site f args:YfID f=true ->YN site f args ->YcR Yz s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Stack|Action];[exact(YfHh start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here)|].
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(D:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ D Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- pose proof L as(_& (hp&old&fresh&warm&Ptr&A&Limit&BsF&TxF&Mf&Top&First&Bs&_) &_).
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YXW en z bs off(n2w 0)ret Bs Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(Gl&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfIC en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte).
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Off:record_offset row<=72)by lia.
refine(proj2(YXW en z bs off _ ret Bs Of Bound _ Run));rewrite Yo by lia;lia.
+intros addr Above;assert(Away:w2n bs+72<=w2n addr)by lia;exact(proj2(YXW en z bs off addr ret Bs Of Bound(or_intror Away)Run)).
+exact(Yhl x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkF 6) (Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run).
Qed.
Theorem YfIG(t:state 64 F)op:YfIE op=true ->eval s Yaq=Some(ValWord op) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdBr s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfIE,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YGZ _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlE _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yvj Yz s P Transport _(Yp0 _ _ P Transport YfID YfIF Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yhl s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End AncestorDispatch.
End Q0J.
Module QbCN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qao QfG Qcd QaH QJ Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaF Qao FrameIterationWork.
Import Parameters.
Import Qbq Qa4 QaR QgR QbC5 QbC4 QdE Qk4 Qcu QaU QbC7.
Import SourceSemantics.
Import Q9c QbCH.
Definition YfIH(bytes:list nat) {F}(start:state 64 F):Prop:=forall x y,reached QG.entry_call start Yce x ->evaluate(start_call,x)=(None,y) ->exists bs pl rows n bo arr tx log builder msg fence first,let live:=YmQ bs pl rows n bo arr tx log builder msg fence first in live y/\ forall head,reached QG.entry_call start driver head ->Yj head=Yj y -> (forall s ep,reached driver head Ybo s ->Ya s(strlit "done")(n2w 1) ->live s ->evaluate(epilogue_call,s)=(None,ep) ->~Y0X s ->live ep) /\ (forall en r z,reached driver head finish_body en ->live en ->evaluate(finish_body,en)=(r,z) ->Yah r ->live z) /\ (forall s t(op:word 8),reached driver head Yz s ->eval s Yaq=Some(ValWord(w2w op)) ->List.In(N.to_nat(w2n op))bytes ->~Yf6F s op ->evaluate(Yz,s)=(None,t) ->live s ->live t).
Definition YfII(bytes:list nat)(done:N):=List.filter(fun i=>negb(N.eqb(N.of_nat i)done))bytes.
End QbCN.
Module QbCO.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import QbCK Q0J QbCN.
Definition YfIJ:=YfII YfI7 64.
End QbCO.
Module QbCP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import Qff QfX Qak QbD Qaq Qac Qaf QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD Qeq QC7 QgH QadH Q9c Qo3 Qq0.
Definition YfIK f:=division_boundary f||bool_decide(f=strlit "trap_with").
Definition YfIL op:=Yxy YfIK 5 op.
Section TrapDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qau.table_instance.
Let P:=fun x:state 64 F=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yib=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Lemma YfIM site f args:YfIK f=true ->YN site f args ->YcR Yz s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(YfHi start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr ws Ws Fit site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
pose proof En as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C YO8 Look)as ->.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction;exfalso.
- exact(YRh _ _ _ Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yk6 _(YkF 1) (Yh guestFn_trap_with)ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x))z _ C Run).
Qed.
Theorem YfIN(t:state 64 F)op:YfIL op=true ->eval s Yaq=Some(ValWord op) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdBr s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfIL,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YGZ _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlE _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yvj Yz s P Transport _(Yp0 _ _ P Transport YfIK YfIM Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yhl s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End TrapDispatch.
Example blobbasefee_checked:YfIL(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End QbCP.
Module QbCQ.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QbCN QbCO QbCP.
Definition YfIO:=YfII YfIJ 74.
End QbCQ.
Module QbCR.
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
Import QN QT QJ Qaf Qeg.
Import alignment.
Import QaP QG QJ QaX QU QN QT Qaf.
Import ProtectedGlobal.
Import QM1 QcC QFt QbL.
Import QNy QLD QKg Qaq QaW QIJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QK3 QNy QIJ Qaym.
Definition YfIP:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example add_path_checked:unique_route YfIP(YeSa 10)(Yh guestFn_u256_addmod)(YeSZ 10) /\branch_slot_route(strlit "m")YfIP(Yh guestFn_u256_addmod)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfIQ {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start(YeSZ 10)s ->YRC s(strlit "m").
Proof.
intros C At;destruct add_path_checked as(U&Slot).
destruct(YeW _ _ _ _ _ _ U C At)as(v&V&Path).
pose proof(YeSU _ _ _ _ _ _ _ U Slot(YJ _ _ C _ _ V)Path)as Same.
destruct Path as(q&u& [= <-] &Edge&_).
assert(Selected:evaluate(YeSW,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(YeSY _ _ Selected)as(j&x&J&D&X).
exists j,x;split;[exact J|split;[cbn[eval]in D|- *;rewrite Same;exact D|exact X]].
Qed.
Definition YfIR(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=Y7L false)|_=>false end.
Example four_division_sites:YeM YfIR QG.entry_call=[Ycrz;YeSZ 10;YeSZ 4;YeSZ 16].
Proof. vm_compute;reflexivity. Qed.
Theorem YfIS {F}(start u:state 64 F):code start=Yi ->reached QG.entry_call start(Yct9 false)u ->exists m,Ya u(strlit "m")m/\w2n m<=16/\YRC u(strlit "d").
Proof.
intros C R;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Ygi(YctA false)(fun _=>false)(fun f=>bool_decide(f=Y7L false))Decls Parents QG.entry_call start u _ C eq_refl eq_refl R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:YfIR p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc3 _ _ _ _ _ C At Mk)as In;rewrite four_division_sites in In;destruct In as[<-|[<-|[<-|[<-|[]]]]].
- change(strlit "digits_divmod"=Y7L false/\ Yb0G=args)in Call;destruct Call as[_<-].
destruct(Ydxc st(strlit "b")(n2w 8)_ ls rt(YJ _ _ C _ _ At)(Ycs1 _ _ C At)Entry)as(_&L&N);exists(n2w 8);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_<-];destruct(Ydxc st(strlit "m")(n2w 10)_ ls rt(YJ _ _ C _ _ At)(YfIQ start st C At)Entry)as(_&L&N);exists(n2w 10);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_<-];destruct(Ydxc st(strlit "m")(n2w 4)_ ls rt(YJ _ _ C _ _ At)(YeSc true start st C At)Entry)as(_&L&N);exists(n2w 4);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_<-];destruct(Ydxc st(strlit "m")(n2w 16)_ ls rt(YJ _ _ C _ _ At)(YeSc false start st C At)Entry)as(_&L&N);exists(n2w 16);split;[exact L|split;[vm_compute;discriminate|exact N]].
Qed.
End QbCR.
Module QbCS.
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
Import QN QT QJ Qaf Qw8 Qeg.
Import alignment.
Import QaP QrL Qw8 QG QJ QaX QN QT Qaf.
Import ProtectedGlobal.
Import QbL.
Import QaW QIJ Qeq Qaa QI1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QOu QbC8 Qeq.
Definition add_store de dv:=add_mark add_high_one(panLang.Store de dv)||add_mark add_high_zero(panLang.Store de dv).
Example add_body_checked:effect_body YcTG add_store(returning_tree YeSQ 12)(Yh guestFn_u256_addmod)=true.
Proof. vm_compute;reflexivity. Qed.
Example high_add_sites k:YeM(add_mark(if k:bool then add_high_one else add_high_zero))QG.entry_call=[YeT4(if k then add_high_one else add_high_zero)].
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma YfIT {F} k(start s t:state 64 F)ws addr r:let site:=YeT4(if k:bool then add_high_one else add_high_zero)in code start=Yi ->reached QG.entry_call start site s ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->w2n ws+640<=w2n addr ->evaluate(site,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros site C At W Bound Run.
pose proof(YeT5 _ start s ws C At W)as U.
set(off:=if k then 64 else 72);set(v:=if k then 1 else 0).
assert(Shape:site=panLang.Store(Op asm.Add[Var Local(strlit "u");Const(n2w off)])(Const(n2w v)))by(destruct k;reflexivity);rewrite Shape in Run.
assert(Ad:eval s(Op asm.Add[Var Local(strlit "u");Const(n2w off)])=Some(ValWord((ws+n2w 424)+n2w off)%w)).
{ apply(Yaeh(strlit "u")_ off s _);[destruct k;reflexivity|exact U]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ad in Run;cbn[eval ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec _)in Run;[injection Run as<- <-|injection Run as<- <-;reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|Ne];[|reflexivity].
exfalso;apply(f_equal w2n)in Eq;assert(S:off<=72)by(destruct k;vm_compute;discriminate);pose proof(w2n_lt addr);rewrite !Yo in Eq by(rewrite ?Yo by lia;lia);lia.
Qed.
End QbCS.
Module QbCT.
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
Import QN QT QJ Qaf Qf9 Qw8 Qvn Qeg.
Import alignment.
Import QaP QN1 QrL Qvn Qf9 Qw8 QG QJ Qav QQ QaX QU QN QT Qac Qag Qaf QY.
Import ProtectedGlobal.
Import QM1 QcC QFt QbL.
Import Qaq QaW QIJ Qeq Qaa QI1 QN3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QOu QbCS QOx QbCR QbC8 Qeq QFt.
Theorem YfIU {F}(en u:state 64 F):code en=Yi ->reached QG.entry_call en QFt.scan_body u ->exists buf m,Ya u(strlit "u")buf/\Ya u(strlit "m")m/\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Ygi(YctA false)(fun _=>false)(fun f=>bool_decide(f=Y7L false))Decls Parents _ en u _ C(ltac:(reflexivity):excludes_site(Yip(YctA false)(fun _=>false))(fun _=>true)QG.entry_call=true)ltac:(reflexivity)R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call& (vs&Args&Lookup&_) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All&Root);pose proof(YaU _ _ All QG.entry_call _ _ _ C ltac:(reflexivity)At)as Good.
assert(Count:YeSp args=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];change(negb(YeSp args)=false)in Good;now apply negb_false_iff in Good. }
destruct(YeSr st args vs Count Args)as(inp&m&d& -> &Cap).
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(Yb0E,(QFt.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(YJ _ _ C _ _ At)in Lookup.
destruct(YeSs _ _ _ _ _ _ _ _ Fn Lookup)as(buf&U&L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Local Abbreviation Yx7:=(Yh guestFn_u256_addmod).
Theorem YfIV {F}(start en z:state 64 F)ws a rv:mapped start ->reached QG.entry_call start Yx7 en ->FLOOKUP(globals en)Yib=Some(ValWord ws) ->w2n ws+640<=w2n a ->evaluate(Yx7,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Bound Run;pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Visit:forall p u,reached Yx7 en p u ->reached QG.entry_call start p u)by(intros;eapply reached_trans;eassumption).
assert(Workspace:forall p u,reached Yx7 en p u ->FLOOKUP(globals u)Yib=Some(ValWord ws)).
{ intros p u At;rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(proj1 Me) (eq_refl:keeps_key Yib YL0 Yx7=true)At));exact W. }
assert(Front:Ybki Yx7 en a YeSQ).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look(Yh guestFn_u256_to_digits).
destruct(YeT7 start u ws(proj1 M) (Visit _ _ At) (Workspace _ _ At)ltac:(pose proof(w2n_lt a);lia))as(p&Ptr&Fit).
apply(Yaek _ _ _ digit_offsets u t p a(Some(panSem.Return v))Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun mem=>mem a)(Yaeg u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look(Yh guestFn_digits_divmod).
destruct(YfIU start u(proj1 M)(Visit _ _ At))as(buf&len&U&_).
destruct(YfIS start u(proj1 M)(Visit _ _ At))as(m&L&Cap&N).
exact(YeSG u t ws buf m a v(path_mapped _ _ _ _ Me At) (Workspace _ _ At)U L N Cap Bound Body). }
refine(Ybkk _ en a(proj1 Me)YcTG add_store(returning_tree YeSQ 12)(YcTI _ _ en a(proj1 Me)Front 12)(YcTH _ en a)_ _ add_body_checked _ _ _(reached_root _ _)Run Logic.I).
intros de dv Check u t r At E Good.
apply orb_true_iff in Check as[One|Zero].
- pose proof(Yc3 _ _ _ _ _(proj1 M) (Visit _ _ At)One)as In;rewrite(high_add_sites true)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite<-Eq in E,Full;exact(YfIT true start u t ws a r(proj1 M)Full Wu Bound E).
- pose proof(Yc3 _ _ _ _ _(proj1 M) (Visit _ _ At)Zero)as In;rewrite(high_add_sites false)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite<-Eq in E,Full;exact(YfIT false start u t ws a r(proj1 M)Full Wu Bound E).
Qed.
End QbCT.
Module QbCU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal QY.
Import Qff QfX Qak QbD Qaq Qac Qaf QeU QaF Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD Qeq QC7 QgH QadH Q9c Qo3 Qq0 QbCT QbC9.
Definition YfIW f:=YcP f||bool_decide(f=strlit "u256_addmod").
Definition YfIX op:=Yxy YfIW 5 op.
Section AddmodDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qau.table_instance.
Let P:=fun x:state 64 F=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yib=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Lemma YfIY site f args:YfIW f=true ->YN site f args ->YcR Yz s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(YfHh start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(At:reached Yz s(Yh guestFn_u256_addmod)en)by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En]).
assert(We:FLOOKUP(globals en)Yib=Some(ValWord ws))by(rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(YJ _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yib YL0 Yz=true)At));exact Ws).
assert(Gl:globals z=globals en)by(apply fmap_eq_flookup;intro key;exact(YbN key _(YbK key 8)(Yh guestFn_u256_addmod)ltac:(vm_compute;reflexivity)en z o C Run)).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfHe en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[|exact(Yhl x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)].
intros addr Above;destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- exact(YfIV start en z ws addr ret M(reached_trans _ _ _ _ _ _ Root At)We ltac:(lia)Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkF 14) (Yh guestFn_u256_addmod)ltac:(vm_compute;reflexivity)en z _ C Run).
Qed.
Theorem YfIZ(t:state 64 F)op:YfIX op=true ->eval s Yaq=Some(ValWord op) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdBr s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfIX,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=YaY s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YGZ _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlE _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yvj Yz s P Transport _(Yp0 _ _ P Transport YfIW YfIY Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yhl s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.
End AddmodDispatch.
Example addmod_byte_checked:YfIX(n2w 8)=true.
Proof. vm_compute;reflexivity. Qed.
End QbCU.
Module QbCV.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QbCN QbCP QbCQ QbCU.
Definition YfIa:=YfII YfIO 8.
End QbCV.
Module QbCW.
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
Import QaM Qar QvB Qav QG QkC QiP QBW Qtb QzD QfT.
Import FrameIterationWork Qa4.
Import QBy Qci QcE Qb7 QiH.
Definition YfIb(p:prog 64):=match p with Seq(If(Cmp _(Var Local x)(panLang.Const _))_ _)_=>bool_decide(x=strlit "expand_by")|_=>false end.
Example expansion_external:forallb(YaF YfIb YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_after_entry:forallb(YaF YfIb YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfIc {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start Ydc u ->YZ u.
Proof.
intros M B Saved Site;destruct(Yf6 _ M B(Yf7 _(proj1 M)Saved))as(Standalone&Pairs).
refine(Yli YfIb start u Ydc 0 expansion_external expansion_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QbCW.
Module Qzn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import asm.
Import QPa QPO Qoz Qtb Q8v QbL Qcu Qav QbCW Qwd QSb QiH Qb9 QG.
Definition YfId f:=negb(bool_decide(f=strlit "extend_memory")).
Definition YfIe:=excludes_site YfIb YfId.
Definition YfIf d:=YdB YdGQ(fst d) ||YaF YfIb YfId d.
Example expansion_owners_checked:forallb YfIf(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YfIg b:=exists f ps sh,List.In f YdGQ/\FLOOKUP Yi f=Some(ps,(b,sh)).
Lemma YfIh(fs:list(funname*(list(varname*shape)*(prog 64*shape))))f ps b sh:forallb YfIf fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->YdB YdGQ f=false ->YfId f=true ->YfIe b=true.
Proof.
intros Checked D Root Allowed;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in Checked;specialize(Checked _ V).
unfold YfIf,YaF in Checked;cbn[fst snd]in Checked;rewrite Root,Allowed in Checked;exact Checked.
Qed.
Local Opaque guestAst.
Lemma YfIi {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->YfId f=true ->YfIe b=true \/YfIg b.
Proof.
intros C(vs&_&L&_)Allowed;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as ->_ _|discriminate L].
destruct(YdB YdGQ f)eqn:Root;[right;exists f,ps,sh;split;[now apply Ym0|exact D]|left].
exact(YfIh(functions guestAst)f ps b sh expansion_owners_checked D Root Allowed).
Qed.
Lemma YfIj {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->YfIe p=true ->YfIe q=true \/YfIg q.
Proof.
intros C Edge;destruct Edge;unfold YfIe;cbn[excludes_site];intros Q;apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(YfIi _ _ _ _ _ _ C H);destruct kind as[[dst[hd|]]|];try exact Q;destruct hd as[k[sh z]];apply andb_true_iff in Q;tauto.
- apply(YfIi _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem YsH {F}(start u:state 64 F):code start=Yi ->reached QG.entry_call start Ydc u ->YdFv u.
Proof.
intros C Hit.
assert(Paths:forall p s,reached QG.entry_call start p s ->YfIe p=true \/exists body en,YfIg body/\reached QG.entry_call start body en/\reached body en p s).
{ intros p s Site;induction Site as[|p s q t Site[Outside|(b&en&Price&At&Path)]Edge];[left;reflexivity| |].
- destruct(YfIj _ _ _ _(YJ _ _ C _ _ Site)Edge Outside)as[H|H];[now left|right;exists q,t;split;[exact H|split;[eapply reached_child;eassumption|apply reached_root]]].
- right;exists b,en;split;[exact Price|split;[exact At|eapply reached_child;eassumption]]. }
destruct(Paths _ _ Hit)as[Bad|(b&en& (f&ps&sh&In&Fn) &At&Path)];[discriminate Bad|].
exact(YdGW f ps b sh en u In Fn(YJ _ _ C _ _ At)Path).
Qed.
End Qzn.
Module QbCX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD Qeq Q9c Qo3.
Import asm.
Import QbCP.
Lemma YfIk {F}(s t:state 64 F)r:Ya s(strlit "expand_by")(n2w 0) ->evaluate(Yh guestFn_extend_memory,s)=(r,t) ->Yj t=Yj s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[Yh guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold Ya in Zero;rewrite Zero in Run;change(word_cmp Equal(n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;reflexivity.
Qed.
Definition YfIl f:=YfIK f||bool_decide(f=strlit "extend_memory").
Section MemoryDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Variables a b:Qau.table_instance.
Let P:=fun x:state 64 F=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yib=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Hypothesis Grow:forall u z r,reached Yz s(Yh guestFn_extend_memory)u -> ~Ya u(strlit "expand_by")(n2w 0) ->P u ->evaluate(Yh guestFn_extend_memory,u)=(r,z) ->Yah r ->P z.
End MemoryDispatch.
End QbCX.
Module QbCY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD Qeq Q9c Qo3.
Import asm.
Import QbCP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD.
Import QbCX QbE Qar Ql3 Qbu QbCP Q9c.
Section GrowingDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yib=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Hypothesis Geometry:forall u,reached Yz s(Yh guestFn_extend_memory)u -> ~Ya u(strlit "expand_by")(n2w 0) ->P u ->YZ u/\Ql3.child_arena u rec/\Yae u ev/\ exists amount,Ya u(strlit "expand_by")amount/\w2n(Y8(memory u)ev 32)+w2n amount+1024<dimword 64.
End GrowingDispatch.
End QbCY.
Module QbCZ.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QbCN QbCP QbCU QbCV QbCY QbCX.
Definition YfIm:=YfII YfIa 81.
End QbCZ.
Module QBj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qbc Qaj Qdu QbD Qbj Qaq Qac Qaf QfX.
Definition Yjp special allow:=Ye8(fun p=>special p||arithmetic_read_only(arithmetic_reader 5)p)(YF1 allow).
Local Opaque arithmetic_reader arithmetic_read_only Ye8 Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcR root start P site f args.
Hypothesis mapped_start:mapped start.
Variable special:prog 64->bool.
Hypothesis special_sound:forall p,special p=true ->Yej root start P p.
Lemma YBB p:Yjp special allow p=true ->Yej root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:Yej root start Lift p).
{ refine(YzC root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Special|Pass].
+destruct(Run q x r t At E)as(D&B);exists t;refine(conj _(conj D(conj B eq_refl))).
apply(special_sound q Special x r t At);[apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]|exact E|exact Flow].
+apply(Same x t);[exact(YdD _(Yb3 5)q Pass x t r(YJ _ _(proj1 mapped_start)_ _ At)E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(Yb3 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QBj.
Module QbCa.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq Qav QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QbCP QbCU Qam Qlo Q2l Qav Qb9.
Definition output_body(revert:bool):=Yh(if revert then guestFn_op_revert else guestFn_op_return).
Definition YfIn(a:exp 64):=match a with Op asm.Add[Var Global k;panLang.Const w]=>bool_decide(k=strlit "ev")&& (bool_decide(w=n2w 104)||bool_decide(w=n2w 120)||bool_decide(w=n2w 128))|_=>false end.
Definition YfIo(p:prog 64):=match p with Store a _=>YfIn a|_=>false end.
Definition YfIp:=Eval vm_compute in grow_preparation 12(source_callees(output_body false)++source_callees(output_body true)).
Definition YfIq:=YdB YfIp.
Example output_helpers_closed:forallb(YaF YfIo YfIq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_scalar_scope revert:scalar_store_scope YfIo YfIq FEMPTY(output_body revert)=true.
Proof. destruct revert;vm_compute;reflexivity. Qed.
Lemma YfIr a:YfIn a=true ->exists i,(i=104 \/i=120 \/i=128) /\a=YfH(strlit "ev")i.
Proof.
intro Q;unfold YfIn in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K&W);apply bool_decide_spec in K;subst.
apply orb_true_iff in W as[W|W];[apply orb_true_iff in W as[W|W]|];apply bool_decide_spec in W;subst;[exists 104|exists 120|exists 128];split;[tauto|reflexivity|tauto|reflexivity|tauto|reflexivity].
Qed.
End QbCa.
Module Qgk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbD Qaq QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD Qeq Q9c Qo3.
Import asm.
Import QbCP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbD Qaq QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdD.
Import QbCX QbE Qar Ql3 Qbu QbCP Q9c QbCY QbCa.
Definition YfIs(rev:bool):=if rev then strlit "op_revert" else strlit "op_return".
Definition YMP(rev:bool):N:=if rev then 253 else 243.
Definition output_callee rev f:=bool_decide(f=YfIs rev).
Example output_code rev:FLOOKUP Yi(YfIs rev)=Some([],(output_body rev,One)).
Proof. destruct rev;vm_compute;reflexivity. Qed.
Section OutputDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start Yz s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yib=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.
Hypothesis Geometry:forall u,reached Yz s(Yh guestFn_extend_memory)u -> ~Ya u(strlit "expand_by")(n2w 0) ->P u ->YZ u/\Ql3.child_arena u rec/\Yae u ev/\ exists amount,Ya u(strlit "expand_by")amount/\w2n(Y8(memory u)ev 32)+w2n amount+1024<dimword 64.
Section HandlerCalls.
Hypothesis HandlerCalls:forall st g argv,YfIl g=true ->YN st g argv ->YcR Yz s P st g argv.
End HandlerCalls.
End OutputDispatch.
End Qgk.
Module QbCb.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QG QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao FrameIterationWork.
Import Parameters.
Import QdD Qbq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QbCN QbCP QbCU QbCY QiH QbE QbCX QbCZ Qgk.
Definition YfIt(byte:N) {F}(start:state 64 F):=forall s u ev rec bs pl rows n bo arr tx log builder msg fence first a b scratch,reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w byte)) ->reached Yz s Ydc u ->~Ya u(strlit "expand_by")(n2w 0) ->YgF u ev rec bs pl rows n bo arr tx log builder msg fence first a b ->FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord scratch) ->Yae u ev/\w2n scratch<=w2n rec.
Local Opaque YfIH YfIt YfIm.
End QbCb.
Module QbCc.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QZ QfG QaH QJ Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import QdD Qbq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QQ QbCP QbCU.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import Qar Qbu Qcl QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import QdD Qab QLu QaM QIL QCI QiH.
Import QbCX QbE Qae5 QQP QarQ QarR QarS.
Theorem YfIu {F}(v out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b amount val:mapped v ->YH ev ->YZ v ->Yae v ev ->Ya v(strlit "expand_by")amount ->w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64 ->YgF v ev rec bs pl rows n bo arr tx log builder msg fence first a b ->evaluate(Ydc,v)=(Some(panSem.Return val),out) ->YgF out ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Mv Ev Arena(fp&Fp&Floor&Length&Cap)Sz Safe(Stack&Driver)Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- exact(Yhl v out ev rec bs pl rows n bo arr tx log builder msg fence first a b(YfIk v out _ Sz Expand) (conj Stack Driver)).
- pose proof Stack as(Active&_&_&_&_&_&f&sp&_&_&_&_&_&_&_&Sp&Fp' &Floor' &Ord&Below).
rewrite Fp in Fp';injection Fp' as<-.
apply(Ye20 v out ev rec bs pl rows n bo arr tx log builder msg fence first a b Ev(expansion_arenas v out val Mv Arena Expand)).
+intros key Key;exact(YdFa v out key val Key(proj1 Mv)Expand).
+exact(proj1(evaluate_invariants _ _ _ _ Expand)).
+exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Expand)))).
+set(base:=Y8(memory v)ev 24)in*;set(len:=Y8(memory v)ev 32)in*;set(cap:=Y8(memory v)ev 40)in*.
assert(B:Yl v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybt).
assert(L:Yl v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybt).
assert(C:Yl v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybt).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
*exact(Ye22 v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia)Expand).
*exact(Ye25 v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand).
+exact(conj Stack Driver).
Qed.
End QbCc.
Module QbCd.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qah QgV Qb7 QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QZ QfG QaG QaH QJ Qa4 FrameIterationWork QaR Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qac FrameIterationWork Qaj.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import SourceSemantics.
Import Qb7 Qah Qaw.
Local Opaque guestAst.
Import Q0J Qah Qaw QQ QbCP QbCU.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ QZ Qao Qa3 Qoa Qa6 QJ QaM Qaj.
Import alignment.
Import Qac Qbu Qcl Qah QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM QIL QCI QiH.
Import QbCX QbE QdS Qej QarT QbCW Qzn.
Theorem YfIv input ctxt s0 k v out ev amount rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start ->reached QG.entry_call start Ydc v ->YH ev ->YF v ev ->Yg8 v ev ->Yae v ev ->Ya v(strlit "expand_by")amount ->evaluate(Ydc,v)=(Some(panSem.Return rv),out) ->Yae out ev.
Proof.
intros D start Pairs Hit Ev Active Stack Buf Sz Expand.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Hit)as Mv.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(Yee v out ev);[|exact Buf].
pose proof(YfIk v out _ Sz Expand)as E;change(Yx(Yj out)=Yx(Yj v));now rewrite E.
- pose proof(YfIc start v M(Yac _ _ _ D)Pairs Hit)as Arena.
destruct(YsH start v(proj1 M)Hit)as(d&Arg&Small);unfold Ya in Arg;rewrite Sz in Arg;injection Arg as<-.
pose proof Buf as(fp&Fp&Floor&Length&Cap).
destruct Stack as(b&h&c&f&sp&_&_&_&_&_&_&_&Sp&Fp' &Floor' &Ord&Below).
rewrite Fp in Fp';injection Fp' as<-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Y8(memory v)ev 24)in*;set(len:=Y8(memory v)ev 32)in*;set(cap:=Y8(memory v)ev 40)in*.
assert(B:Yl v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybt).
assert(L:Yl v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybt).
assert(C:Yl v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybt).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
+exact(Ye28 v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia)Expand Buf).
+exact(Ye29 v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Buf).
Qed.
End QbCd.
Module QbCe.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ QgV Qb7 QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QfG QaH QJ Qaf QY Qa4 FrameIterationWork QaR Qab Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao Qac FrameIterationWork Qaj QeU.
Import Parameters.
Import QdD Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Import Qb7 Qaw.
Local Opaque guestAst.
Import Q0J Qaw QQ QbCP QbCU QbCW Qzn QbCY QiH QbE QbCX Qgk.
Import HostMemory.
Import QbCc Qq0 QbD Qaq Q9c Qo3 QbCP QdS QbCd.
Definition YfIw f:=YcP f||bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "extend_memory").
Section Handler.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Yg7 start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qau.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yae x ev.
Lemma YfIx x y:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof. intros E A B(L&Buf);split;[exact(YdBp x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E A B L)|exact(Yee x y ev E Buf)]. Qed.
Lemma YfIy site f args:YcP f=true ->YN site f args ->YcR Yz s P site f args.
Proof.
intros Check Here x p ls rt o z Visit(Live&Buf)En Run Good.
split;[exact(YfHh start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M At Fr site f args Check Here x p ls rt o z Visit Live En Run Good)|].
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Visit)as Mx.
destruct(proj1 Live)as(Ex&_&_&St).
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Ydbz x z f args p ls rt ev o Slot Mx Ex En Run Buf).
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
exact(Ydc0(set_locals ls(dec_clock x))z ev o Mx Fr Ex Run Good Buf).
- apply bool_decide_spec in Push;subst f;destruct(YEj x args p ls rt(proj1 Mx)En)as(-> &Width).
exact(Ydc1(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Run Good Buf).
Qed.
Lemma YfIz site f args:YfIw f=true ->YN site f args ->YcR Yz s P site f args.
Proof.
intros Check Here;unfold YfIw in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Trap]|Grow];[exact(YfIy site f args Stack Here)| |].
- apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit Live En Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Visit))as C.
pose proof En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C YO8 Found)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
+exact(YRh _ _ _ Run).
+change(tag=strlit "EvmErr")in Good;subst tag.
exact(Yk6 _(YkF 1) (Yh guestFn_trap_with)ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x))z _ C Run).
- apply bool_decide_spec in Grow;subst f;intros x p ls rt o z Visit(Live&Buf)En Run Good.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Visit))as C.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u)by(eapply reached_child;[exact(reached_trans _ _ _ _ _ _ At Visit)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
+pose proof(YfIc start u M(Yac _ _ _ D)Pairs Hit)as Arena.
destruct(YsH start u(proj1 M)Hit)as(amount&Arg&Small).
split.
*apply(YfIu u z ev rec bs pl rows n bo arr tx log builder msg fence first a b amount rv(path_mapped _ _ _ _ M Hit)Fr Arena Buf Arg);[|exact(Yhl x u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live)|exact Run].
destruct Arena as(h&fp&sp& (_&Fp&Sp) &_&_&_&Ord&Bound&_).
change(Yae u ev)in Buf;destruct Buf as(f&Fp' &Floor&Len&Cap);rewrite Fp in Fp';injection Fp' as<-.
change(w2n sp<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia.
*destruct(proj1 Live)as(Ex&_&_&St);exact(YfIv input ctxt s0 k u z ev amount rv D Pairs Hit Fr Ex St Buf Arg Run).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _ C Run).
Qed.
End Handler.
End QbCe.
Module QbCf.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qaa QfG QaG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qaa FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QQ QbCP QbCU Qam Qaa Q2l QdM QbCa.
Lemma YfJ0 {F}(en s t:state 64 F)revert ev i rhs r:mapped en ->YH ev ->YF s ev ->(i=104 \/i=120 \/i=128) ->reached(output_body revert)en(Store(YfH(strlit "ev")i)rhs)s ->evaluate(Store(YfH(strlit "ev")i)rhs,s)=(r,t) ->globals t=globals s/\forall x,YmA(w2n(ev+n2w i)%w)8 x ->memory t x=memory s x.
Proof.
intros M Fr Ev Off At Run.
assert(Slot:YfIn(YfH(strlit "ev")i)=true)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Room:w2n ev+280<dimword 64)by(destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(I:i+8<=280)by intuition lia.
assert(Width:forall v,eval s rhs=Some v ->8*N.of_nat(List.length(flatten v))<=8).
{ intros v V;destruct(YMd YfIo YfIq output_helpers_closed(output_body revert)FEMPTY(output_scalar_scope revert)en s _ rhs(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Slot v V)as(w& ->);cbn;lia. }
exact(YNp _ _ s t r(ev+n2w i)%w 8(YdJ s _ ev i Ev)ltac:(rewrite Yo by lia;lia)Width Run).
Qed.
End QbCf.
Module QbCg.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qaa QbK QZ QfG QaG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qaa FrameIterationWork.
Import Parameters.
Import QdH QdD Qbq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QbCP QbCU QbCY QbE QbCX Qbu Qgk.
Import HostMemory.
Import QbCe Qbb QdS ProtectedGlobal QdH QfR.
Import Qo7 Qhm.
Theorem YfJ1 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b start size:YH ev ->w2n(Y8(memory s)ev 24)<=start ->start+size<=w2n(Y8(memory s)ev 24)+w2n(Y8(memory s)ev 32) ->YQf s t start size ->memaddrs t=memaddrs s ->be t=be s ->YgF s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yae s ev ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yae t ev.
Proof.
intros Fr From To(G&W)D Byte(Stack&Driver)Buf.
pose proof Buf as(fp&Fp&Floor&Length&Cap).
pose proof Stack as(Ev&Cur&Empty&base&height&cap&other&sp&B&H&C&Rest).
destruct Rest as(Sz&CapS&Bot&Fit&Sp&Fp' &Floor' &Ord&Below);rewrite Fp in Fp';injection Fp' as<-.
set(mem:=Y8(memory s)ev 24)in*;set(len:=Y8(memory s)ev 32)in*.
assert(Field:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros i I;unfold Yl;apply W;right;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split|].
- split;[unfold YF;now rewrite G|split;[now rewrite G|split;[unfold empty_word in*;now rewrite G|]]].
exists base,height,cap,fp,sp;rewrite !Field by lia;rewrite G;auto 12.
- apply(YzV s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Driver).
+intros;now rewrite G.
+exact D.
+exact Byte.
+intros x X;apply W;left;lia.
+intros i I;apply Field;cbn in I;intuition lia.
- apply(Yjs s t ev);[now rewrite G|intros i I;apply Field;unfold YnG in I;lia|exact Buf].
Qed.
End QbCg.
Module QbCh.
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
Import QT QN.
Open Scope N_scope.
Import QiF Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL Qb9 QCI.
Import Qlo Qav Qoa Qbp Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ QDU QCC QHa Qbp Qav Qi7 Qb9 QiF.
Definition wide_body:=Yh guestFn_op_mstore.
Definition wide_args:=[Var Local(strlit "value");Op asm.Add[YgZ 24;Var Local(strlit "s")]]:list(exp 64).
Definition YfJ2:=panLang.Call(Some(None,None))(strlit "u256_to_be32")wide_args.
Definition YfJ3(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32")|_=>false end.
Definition YfJ4:=Eval vm_compute in grow_preparation 16(map strlit["stack_pop";"charge_with_memory";"sat_word";"pc_add";"u256_to_be32"]).
Definition YfJ5:=YdB YfJ4.
Example YfJ6:forallb(YaF YfJ3 YfJ5)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example wide_callees:YfJ5(strlit "stack_pop")=true/\YfJ5(strlit "charge_with_memory")=true/\YfJ5(strlit "sat_word")=true/\YfJ5(strlit "pc_add")=true/\YfJ5(strlit "u256_to_be32")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfJ7 {F}(s:state 64 F)f args body ls rt q u:code s=Yi ->entry_call s f args body ls rt ->YfJ5 f=true ->YfJ3 q=true ->reached body(set_locals ls(dec_clock s))q u ->False.
Proof.
intros C E A Mq R;pose proof(YeP YfJ3 YfJ5 YfJ6 s f args body ls rt C E A)as X.
pose proof(YaU YfJ3 YfJ5 YfJ6 body(set_locals ls(dec_clock s))q u C X R)as B.
congruence.
Qed.
Lemma YfJ8 {F}(s:state 64 F)k sh f args q tg u:code s=Yi ->YfJ5 f=true ->YfJ3 tg=true ->reached(DecCall k sh f args q)s tg u ->exists val z body ls rt,entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\reached q(set_var k val(set_locals(locals s)z))tg u.
Proof.
intros C A Mq R;destruct(Ya5 _ _ _ _ R)as[(Eq&_)|(p&st&Step&More)].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;match goal with H:entry_call _ _ _ _ _ _|- _=>exact(YfJ7 _ _ _ _ _ _ _ _ C H A Mq More)end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|exact More]]].
Qed.
Lemma YfJ9 {F}(s:state 64 F)f args q tg u:code s=Yi ->YfJ5 f=true ->bool_decide(f=strlit "u256_to_be32")=false ->YfJ3 tg=true ->reached(Seq(panLang.Call(Some(None,None))f args)q)s tg u ->exists t',evaluate(panLang.Call(Some(None,None))f args,s)=(None,t') /\reached q t' tg u.
Proof.
intros C A N Mq R;destruct(Ya5 _ _ _ _ R)as[(Eq&_)|(p&st&Step&More)].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;destruct(Ya5 _ _ _ _ More)as[(Eq&_)|(p' &st' &Step' &More')].
{ rewrite<-Eq in Mq;change(bool_decide(f=strlit "u256_to_be32")=true)in Mq;congruence. }
inversion Step';subst;match goal with H:entry_call _ _ _ _ _ _|- _=>exact(YfJ7 _ _ _ _ _ _ _ _ C H A Mq More')end.
- exists st;split;assumption.
Qed.
Lemma YfJA {F}(s t:state 64 F)tg:code s=Yi ->YfJ3 tg=true ->reached YfJ2 s tg t ->tg=YfJ2/\t=s.
Proof.
intros C Mark R;destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(p&u&Edge&More)];[auto|].
unfold YfJ2 in Edge;inversion Edge;subst;exfalso;eapply YfJ7;[exact C|eassumption|vm_compute;reflexivity|exact Mark|exact More].
Qed.
End QbCh.
Module QbCi.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL QaZ Qa1T.
Import backend_common.
Import Qet Qax Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import QvJ Qao QaeN Qwj QrP Qq6 QEe.
Lemma YfJB {F}(s t:state 64 F)off size rv:mapped s ->Ya s(strlit "s")off ->Ya s(strlit "n")size ->dimword 64<=w2n off+w2n size ->evaluate(YT6,s)=(Some(panSem.Return rv),t) ->rv=panSem.RStruct[ValWord YjW;ValWord(n2w 0)].
Proof.
intros M Off Size Over Run.
unfold YT6,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YaL1 entry mid off out eq_refl Body)as(endpoint& -> &Min).
assert(Max:endpoint=YjW).
{ destruct(decide(endpoint=YjW))as[Yes|No];[exact Yes|].
destruct(Y8w entry mid off size(ValWord endpoint)eq_refl eq_refl Body ltac:(intro H;injection H as H;contradiction))as(w&Eq&Sum).
pose proof(w2n_lt w);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:Ya u(strlit "endp")endpoint)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const YjW))=Some(ValWord(if bool_decide(endpoint=YjW)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
assert(Test:bool_decide(endpoint=YjW)=true)by(now apply bool_decide_spec).
rewrite Test in G;pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Early.
change(Some(panSem.RStruct[ValWord YjW;ValWord(n2w 0)])=Some rv)in Early;now injection Early.
Qed.
Local Opaque YT6.
Lemma YfJC {F}(s t:state 64 F)a b c d h i j k rv:mapped s ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->dimword 64<=w2n(Yhy a b c d)+w2n(Yhy h i j k) ->evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->rv=panSem.RStruct[ValWord YjW;ValWord(n2w 0)].
Proof.
intros M Start Size Over E;destruct(decide(Yjv h i j k=YKy))as[Z|NZ].
{ injection Z as -> -> -> ->;change(w2n(Yhy(n2w 0)(n2w 0)(n2w 0)(n2w 0)))with 0 in Over;pose proof(w2n_lt(Yhy a b c d));lia. }
unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(YdHU s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q(Yjv h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity)eq_refl ltac:(intros en mid out A;exact(YaSh en mid h i j k out A NZ))E)as(u&z&Mu&Du&Lu&Guard)end.
assert(Z:Ya u(strlit "z")(n2w 0))by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(Yjv a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(YdHV _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v&last&Mv&Dv&Lv&Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(Yjv h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(YdHV _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w&final&Mw&Dw&Lw&Run).
apply(YfJB w final(Yhy a b c d)(Yhy h i j k)rv Mw);try assumption.
- unfold Ya;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
- unfold Ya;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End QbCi.
Module QbCj.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL Qa1T.
Import backend_common.
Import Qax Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import QvJ Qaj QaG Qao QaeN QrP Qq6 Qft.
Local Opaque YT6.
Import QaeD QdF QjF Qab Qbc Qaj QbCi Qwu Qadz QvK.
Lemma YfJD {F}(s t:state 64 F)q rv a b c d h i j k:mapped s ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->dimword 64<=w2n(Yhy a b c d)+w2n(Yhy h i j k) ->evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->exists f dl(mid last:state 64 F),mapped mid/\Yx mid=Yx s/\ locals mid=locals s|+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last/\globals t=globals last/\ f=YjW/\dl=n2w 0.
Proof.
intros M Sa Sz Over Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yht);(strlit "size",Yht)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Well in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(V:val=panSem.RStruct[ValWord YjW;ValWord(n2w 0)])by(exact(YfJC entry z a b c d h i j k val M eq_refl eq_refl Over Body));subst val.
pose proof(YdD _(Yb3 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists YjW,(n2w 0),mid,u end.
split;[exact(YI _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;reflexivity]]]]]].
Qed.
Theorem YfJE {F}(s t:state 64 F)ev base a b c d h i j k rv:mapped s ->YF s ev ->Ya s(strlit "base")base ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->dimword 64<=w2n(Yhy a b c d)+w2n(Yhy h i j k) ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\forall addr,addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr.
Proof.
intros M Ev Bs Sa Sz Over Run;unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YfJD s t _ rv a b c d h i j k M Sa Sz Over Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Max& ->).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
  destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
  lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yrk _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord YjW))as[->|NE];[eexists;reflexivity|].
destruct(Y8w aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(YdD _(Yb3 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(YI6 gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
  destruct(Yrk _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
assert(Zero:Ya een(strlit "expand_by")(n2w 0))by reflexivity.
pose proof(YdEx een z3 v3 Zero Cr3)as Frame.
destruct(YdHq _ _ _ _ Tail4)as(Mt&Gt).
split.
- rewrite Gtl,Elast;change(globals u=globals s);rewrite Gt;change(globals z3=globals s);rewrite(f_equal(@globals 64 F)Frame:globals z3=globals z2),Gz2;exact Ggen.
- intros addr A B;rewrite Mtl,Elast;change(memory u addr=memory s addr);rewrite Mt;change(memory z3 addr=memory s addr);rewrite(f_equal(@memory 64 F)Frame:memory z3=memory z2),Mz2 by assumption;now rewrite<-Mgen.
Qed.
End QbCj.
Module QbCk.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ QZ Qc2 Qao Qa3 Qoa Qa6 QaZ QJ QaM Qbm.
Import alignment.
Import Qbu Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qoa Qbp Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ Qaa QDU QCC QHa QrP Qe8 Qbp Qq6 Qbc Qi7 Qc2 Qbm QaG Qbe Qh0 Qft Q9i Qarc QbCh.
Definition YfJF:=match wide_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfJG:=match YfJF with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfJH:=match YfJG with Seq _ q=>q|_=>panLang.Skip end.
Definition YfJI:=match YfJG with Seq c _=>c|_=>panLang.Skip end.
Definition YfJJ:=match YfJH with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfJK:=match YfJJ with Seq _ b=>b|_=>panLang.Skip end.
Example wide_shape:wide_body=DecCall(strlit "start")quad(strlit "stack_pop")[]YfJF/\ YfJF=DecCall(strlit "value")quad(strlit "stack_pop")[]YfJG/\ YfJG=Seq YfJI YfJH/\ YfJI=panLang.Call(Some(None,None))(strlit "charge_with_memory")[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(n2w 32);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]] /\ YfJH=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]YfJJ/\ YfJJ=Seq YfJ2 YfJK/\ YfJK=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QagC.
Local Opaque evaluate Yi guestAst.
Import QbCj Qbu.
Theorem YfJL {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(Yjv a b c d)),z) ->w2n(Yhy a b c d)+32<=w2n cur \/ (w2n(Yhy a b c d)+32<=dimword 64+w2n(Y8(memory e)ev 40) /\ P(Yhy a b c d)))) ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached wide_body e tg u ->YfJ3 tg=true ->tg=YfJ2/\exists len offset,Yl u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset+32<=w2n len \/ (heapEnd<=w2n offset/\ w2n offset+32<=dimword 64+w2n(Y8(memory u)ev 40) /\P offset)).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(Yl e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
destruct wide_shape as(B0&B1&B2&Bc&B3&B4&B5).
destruct wide_callees as(Mp&Mc&Msw&Mpc&_).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Yht)))by(vm_compute;reflexivity).
  rewrite B0 in R.
destruct(YfJ8 e _ _ _ _ _ _ u C Mp Mq R)as(v1&z1&b1&ls1&rt1&E1&Run1&Sh1&R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(YFR(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev(Ye4 _ ev 16 sp0 Ev(Ycn _ ev 16 M1 Fr ltac:(lia)eq_refl)S16)Run1)as(G1&C16&Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(YI _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia)N)). }
  rewrite B1 in R1.
assert(C1:code e1=Yi)by exact(proj1 Me1).
destruct(YfJ8 e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2&z2&b2&ls2&rt2&E2&Run2&Sh2&R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(YFR(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1(Ye4 _ ev 16 _ Ev1(Ycn _ ev 16 M2 Fr ltac:(lia)eq_refl)C16)Run2)as(G2&_&Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(YI _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia)N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
  rewrite B2,Bc in R2.
assert(C2:code e2=Yi)by exact(proj1 Me2).
destruct(YfJ9 e2 _ _ _ _ u C2 Mc eq_refl Mq R2)as(e3&Call3&R3).
destruct(call_none _ _ _ _ Call3)as(b&ls&rt&vr&z&Entry&Run& ->).
assert(FCW:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",Yht);(strlit "size",Yht)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(YFP v1 Sh1)as(a1&b1' &c1&d1& ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(Yjv a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(Yjv(n2w 32)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb&Lst&Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:YF en ev)by(unfold YF;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->Yl en ev o=Yl e ev o).
{ intros o Ho N;unfold Yl;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/w2n(Yhy a1 b1' c1 d1)+32<=w2n cur \/ (w2n(Yhy a1 b1' c1 d1)+32<=dimword 64+w2n(Y8(memory e)ev 40) /\ P(Yhy a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs& [= <-] &Look&_).
pose proof(proj1(proj2(YdSH e(strlit "stack_pop") [] [] (Yh guestFn_stack_pop)Yht b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=Yhy a1 b1' c1 d1)in*.
assert(Class:exists len,Yl z ev 32=panSem.Word len/\(w2n off+32<=w2n len \/ (heapEnd<=w2n off/\w2n off+32<=dimword 64+w2n(Y8(memory z)ev 40) /\P off))).
{ destruct(classic(w2n gas<18446744073709551615 \/w2n off+32<=w2n cur \/w2n off+32<=68719476736))as[Bound|Big].
- destruct(Ye2L en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0)Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32)ltac:(rewrite Kn by lia;exact M64)Bound Al Limit Run)as[Zero|(len&Z32&Cov&_)].
{ vm_compute in Zero;discriminate Zero. }
exists len;split;[exact Z32|left;exact Cov].
- destruct Safe as[Low|[Old|[Span Case]]];[tauto|tauto|].
assert(Enough:w2n off+32<=dimword 64+w2n(Y8(memory z)ev 40)).
{ destruct(N.lt_ge_cases(w2n off+32)(dimword 64))as[Small|Over];[lia|].
destruct(YfJE en z ev(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0)vr Men Evn Lb Lst Lsz Over Run)as(_&Words).
assert(Same:Yl z ev 40=Yl e ev 40).
{ rewrite<-(Kn 40 ltac:(lia)ltac:(lia));apply Words;apply Off;lia. }
change(w2n off+32<=dimword 64+w2n(theWord(Yl z ev 40)));now rewrite Same. }
destruct(Yl z ev 32)as[len];exists len;split;[reflexivity|right;split;[change heapEnd with 33806089704;lia|auto]]. }
destruct Class as(len&Z32&Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(YI _ _ _ _ Run Men).
assert(C3:code e3=Yi)by exact(proj1 Me3).
  rewrite B3 in R3.
destruct(YfJ8 e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4&z4&b4&ls4&rt4&E4&Run4&Sh4&R4).
assert(FSW:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yht)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(Yjv a1 b1' c1 d1)).
{ destruct E4 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
cbn;reflexivity. }
pose proof(YdHT(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(YdD _(Yb3 5)_ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(Yhy a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
  assert(C4:code e4=Yi)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=YfJ2/\u=e4).
{ destruct(Ya5 _ _ _ _ R4)as[(Eq&_)|(p&st&Step&More)];[rewrite<-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- exact(YfJA _ _ _ C4 Mq More).
- exfalso;rewrite B5 in More.
assert(Cst:code st=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(YfJ9 st _ _ _ _ u Cst Mpc eq_refl Mq More)as(t' &_&Rr).
destruct(Ya5 _ _ _ _ Rr)as[(Eq&_)|(p' &st' &Step' &_)];[rewrite<-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(Yhy a1 b1' c1 d1);split].
- unfold Yl;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply YaT|change(memory e4)with(memory z4);rewrite Mz4;exact Cov].
Qed.
End QbCk.
Module Q3p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qcs Qr0.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qko SiteTracker QJ Qcs.
Open Scope N_scope.
  Section Split.
Context {F:Type}(isW:funname->bool)(rb:prog 64)(start:state 64 F).
Lemma act_step b0 e0 p(s:state 64 F)q u:act isW rb start b0 e0 p s ->lchild p s q u ->act isW rb start b0 e0 q u.
Proof.
intros A L;inversion A;subst.
- apply act0;eapply lrs;eassumption.
- eapply act1;try eassumption;eapply lrs;eassumption.
Qed.
Theorem YfJM q(u:state 64 F):reached rb start q u -> (exists b0 e0,act isW rb start b0 e0 q u) \/exists b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s/\YN p f args/\isW f=true/\ QJ.entry_call s f args bd ls rt/\reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;exists rb,start;apply act0;apply lr0|].
destruct IH as[(b0&e0&A)|(b0&e0&p0&s0&f&args&bd&ls&rt&A&Here&Wf&En&Rb)].
- destruct(YdMv p s q u Step)as[L|(f&args&ls&rt&Here&En& ->)].
+left;exists b0,e0;exact(act_step b0 e0 p s q u A L).
+destruct(isW f)eqn:Wf.
*right;exists b0,e0,p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|apply reached_root]]]].
*left;exists q,(set_locals ls(dec_clock s));eapply act1;[exact A|exact Here|exact Wf|exact En|apply lr0].
- right;exists b0,e0,p0,s0,f,args,bd,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]]].
Qed.
Theorem YfJN(a:word 64): (forall b0 e0 de dv s dst v,act isW rb start b0 e0(panLang.Store de dv)s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->misses_words a dst(flatten v)) -> (forall b0 e0 de dv s dst,act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->a<>byte_align dst) -> (forall b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s ->YN p f args ->isW f=true ->QJ.entry_call s f args bd ls rt ->Yft bd(set_locals ls(dec_clock s))a) ->Yft rb start a.
Proof.
intros Ws Wb Calls;split.
- intros de dv s dst v R D V.
destruct(YfJM _ _ R)as[(b0&e0&A)|(b0&e0&p&s0&f&args&bd&ls&rt&A&Here&Wf&En&Rb)].
+exact(Ws b0 e0 de dv s dst v A D V).
+exact(proj1(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst v Rb D V).
- intros de dv s dst R D.
destruct(YfJM _ _ R)as[(b0&e0&A)|(b0&e0&p&s0&f&args&bd&ls&rt&A&Here&Wf&En&Rb)].
+exact(Wb b0 e0 de dv s dst A D).
+exact(proj2(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst Rb D).
Qed.
End Split.
End Q3p.
Module QTJ.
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
Import Qb9 Qaq QN QT QJ Qaf Qav Qlo SiteTracker.
Lemma YNU {F} mark allow root(start:state 64 F)q u:forallb(YaF mark allow)(functions guestAst)=true ->forallb(YaF(fun _=>false)allow)(functions guestAst)=true ->excludes_site(fun _=>false)allow root=true ->code start=Yi ->reached root start q u ->mark q=true ->lreach root start q u.
Proof.
intros Marks Calls Root C R Mark;destruct(YPl _ _ _ _ R)as[L|(site&x&f&args&b&ls&rt&At&Here&En&Inside)];[exact L|].
assert(Scope:excludes_site(fun _=>false)allow site=true).
{ clear -At Root Calls C;induction At;[exact Root|eapply YAN;[exact Calls|exact(YJ _ _ C _ _ At)|eassumption|assumption]]. }
assert(A:allow f=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[excludes_site]in Scope.
- repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto.
- cbn in Scope;repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto. }
pose proof(YJ _ _ C _ _ At)as Cx.
pose proof(YeP mark allow Marks _ _ _ _ _ _ Cx En A)as Free.
pose proof(YaU mark allow Marks _ _ _ _(Cx:code(set_locals ls(dec_clock x))=Yi)Free(Yaa _ _ _ _ Inside))as Bad;congruence.
Qed.
Definition YH8:=Yh guestFn_copy_from_buffer.
Definition YfJO(p:prog 64):=match p with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "buffer_read")|_=>false end.
Definition YfJP:=Eval vm_compute in grow_preparation 16(source_callees YH8).
Definition reader_member:=YdB YfJP.
Example reader_lexical_scope:forallb(YaF YfJO reader_member)(functions guestAst)=true/\ forallb(YaF(fun _=>false)reader_member)(functions guestAst)=true/\excludes_site(fun _=>false)reader_member YH8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfJQ {F}(en u:state 64 F)q:code en=Yi ->reached YH8 en q u ->YfJO q=true ->lreach YH8 en q u.
Proof. destruct reader_lexical_scope as(M&C&B);exact(YNU _ _ _ _ _ _ M C B). Qed.
End QTJ.
Module QbCl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ Qao QG.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QT QiH QN.
Import QaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qac QJ Qab SiteEm Qem.
Import QarV.
Definition expansion_result_length {F}:=@QarV.expansion_result_length F.
Theorem YfJR {F}(start s t:state 64 F)ev rv:mapped start ->reached QG.entry_call start Ydc s ->YH ev ->YF s ev ->YdK s ev ->evaluate(Ydc,s)=(Some(panSem.Return rv),t) ->YdK t ev.
Proof.
intros M At Fr Ev(len&L&Al)Run.
destruct(YdIY QG.entry_call start s(proj1 M)eq_refl At)as(size&Sz&Bound&Align).
rewrite<-(n2w_w2n len)in L;rewrite<-(n2w_w2n size)in Sz.
pose proof(expansion_result_length s t ev(w2n len)(w2n size)rv(path_mapped _ _ _ _ M At)Fr Ev L Sz Run)as New.
exists(n2w(w2n len+w2n size));split;[exact New|].
rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod(w2n len+w2n size)18446744073709551616 ltac:(discriminate))as E.
pose proof(N.div_mod(w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod(w2n size)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.
End QbCl.
Module QbCm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ.
Import Quw PlacedSites RunInvCont SiteEm QiH.
Import QbCl QbE Qcl Qbu QQP QeL QvZ Qvp Qwj QrP Qq6 QvJ Qam QjF Qh0 Qi7 QuY Qj4 Qft Qc2 Qbm Qow Qa6 SiteTracker Qaq.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YfJS {F}(e u:state 64 F)q args(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->lreach(Yh guestFn_op_returndatacopy)e q u ->YN q(strlit "memcpy")args ->Yae u ev ->forall dst src sz,extra.OPT_MMAP(eval u)args=Some[ValWord dst;ValWord src;ValWord sz] ->w2n(Y8(memory u)ev 24)<=w2n dst/\w2n dst+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Here Buf.
destruct(Yl e ev 16)as[sp0]eqn:S16;destruct(Yl e ev 24)as[mem]eqn:M24;destruct(Yl e ev 40)as[cap]eqn:M40.
destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold Yh in R;cbn[guestFn_op_returndatacopy body]in R.
  destruct(Yl9 _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YFP v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
  destruct(Yl9 _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "rstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2&S2&G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
  destruct(Yl9 _ _ _ _ _ _ _ _ R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3&S3&G3).
destruct(YFP v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite Yks by discriminate;unfold s2;rewrite Yks by discriminate;unfold s1;exact(YqD _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(YqD _ _ _ _)).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yht)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yht);(strlit "size",Yht)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
  destruct(Yl9 _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(Yoy s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yht)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(Yjv h i j k))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHT _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
  destruct(Yl9 _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !Yks by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !Yks by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(Yhy h i j k)))by(unfold s5;rewrite Yks by discriminate;unfold s4;exact(YqD _ _ _ _)).
  destruct(Yl9 _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6&Mz6).
destruct(Yoy s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply YdFl in Q6;[|exact(proj1 W5)];destruct Q6 as(fee&dl& -> &Bd).
assert(Cov:fee<>YjW ->Yhy h i j k=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5&M5&G5&C24&C32&C40).
refine(YdHW _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6); [unfold YF;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
  assert(Gas6:Yl s6 ev 64=panSem.Word gas).
{ unfold Yl,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite Yks by discriminate;unfold s5;exact(YqD _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(YqD _ _ _ _)).
  destruct(Yl9 _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(Yoy s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yl s7 ev 64=panSem.Word gas)by(unfold Yl,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
  destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(Yoy s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite YqD;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ybb(strlit "ev")64)=Some(ValWord gas)).
{ apply(Ye4 gen ev 64 gas EvG);[exact(Ycn gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(YX2 gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>YjW).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord YjW))as[Eq|NE].
- injection Eq as ->;change(w2n YjW)with 18446744073709551615 in Debit;lia.
- destruct(Y8w aen z7 xa YjW(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n YjW)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YI6 gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YI _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yl,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite Yks by discriminate;exact Lx6).
  destruct(Yl9 _ _ _ _ _ _ _ _ R8)as[(-> &_)|(b9&ls9&rt9&v9&z9&En9&E9&Sh9&R9)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s8(strlit "sat_word")_ b9 ls9 rt9(strlit "rs")v9 z9 W8 ltac:(vm_compute;reflexivity)En9 E9)as(W9&Mz9).
set(s9:=set_var _ _ _)in R9,W9.
destruct(Yl9 _ _ _ _ _ _ _ _ R9)as[(-> &_)|(b10&ls10&rt10&v10&z10&En10&E10&Sh10&R10)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s9(strlit "add_sat")_ b10 ls10 rt10(strlit "endp")v10 z10 W9 ltac:(vm_compute;reflexivity)En10 E10)as(W10&Mz10).
set(s10:=set_var _ _ _)in R10,W10.
assert(Lx10:FLOOKUP(locals s10)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s10,s9;rewrite !Yks by discriminate;exact Lx8).
  destruct(lreach_seq _ _ _ _ _ R10)as[(-> &_)|[Rl|(w11&E11&R11)]];[notsite Here| |].
{ destruct(YdMx _ _ _ _ _ _ Rl)as[(-> &_)|(gw&_&Rb)];[notsite Here|].
destruct(negb _);apply YJp in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)|subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
apply YdMz in E11;subst w11.
  destruct(lreach_seq _ _ _ _ _ R11)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(Yoy s10 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W10)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx10;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(Ydc,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W10 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yl z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite<-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YF;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Te:YF z12 ev).
{ unfold YF;rewrite(YdFa een z12(strlit "ev")v12 ltac:(cbn;auto 12)C10 Eb12),Ge;exact Ev. }
set(s12:=set_locals(locals s10)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(Yhy h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !Yks by discriminate;unfold s8,s7;cbn[set_locals locals];rewrite !Yks by discriminate;unfold s6,s5;rewrite !Yks by discriminate;unfold s4;exact(YqD _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !Yks by discriminate;unfold s8,s7;cbn[set_locals locals];rewrite !Yks by discriminate;unfold s6;rewrite Yks by discriminate;exact Lm5. }
  destruct(lreach_seq _ _ _ _ _ R12)as[(-> &_)|[Rl|(w13&E13&R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> &_)|[Rl|(w14&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YJp in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdMx _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJp in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(Yl9 _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&R14)];[notsite Here|].
apply YFA in R14;destruct R14 as(-> & ->).
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(Yoy s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yht)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(Yjv a b c d))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHT _ z14 a b c d v14 FLm E14)as ->.
destruct(YAn s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14&Gz14).
assert(NZ:Yhy h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
set(u:=set_var(strlit "ms")(ValWord(Yhy a b c d))(set_locals(locals s12)z14)).
set(mem_now:=Y8(memory u)ev 24).
assert(U24:Yl u ev 24=panSem.Word mem_now)by apply Ybt.
assert(U32:Yl u ev 32=panSem.Word(cur+dl)%w)by(unfold Yl,u;cbn[memory set_var set_locals];rewrite Mz14;unfold s12;cbn[memory set_locals];exact T32).
assert(Evu:YF u ev)by(unfold YF,u;cbn[globals set_var set_locals];rewrite Gz14;unfold s12;cbn[globals set_locals];exact Te).
change(w2n cur<=2965299200)in Limit.
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[YN]in Here;destruct Here as[_ Ea];subst args.
intros dst src sz A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
destruct(YJH _ _ _ _ A1)as(aa1&bb1&L1&B1&Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem_now Evu L1 U24)as Ha1;injection Ha1 as ->.
unfold u in B1;cbn[eval]in B1;rewrite YqD in B1;injection B1 as<-.
unfold u in A3;cbn[eval]in A3;rewrite Yks in A3 by discriminate;rewrite Ln12 in A3;injection A3 as<-.
assert(End:Y8(memory u)ev 32=(cur+dl)%w)by(unfold Y8;unfold Yl in U32;rewrite U32;reflexivity).
change(Yae u ev)in Buf;destruct Buf as(ptr&Ptr&BaseLow&Length&Fit);rewrite End,Lw in Length.
assert(Sum:w2n(mem_now+Yhy a b c d)%w=w2n mem_now+w2n(Yhy a b c d)).
{ apply wadd;unfold mem_now;pose proof(w2n_lt ptr);lia. }
rewrite End,Lw;fold mem_now;rewrite Sum;lia.
Qed.
End QbCm.
Module QbCn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qsa QdS Qej Qcn QbK QaG QZ QTQ Qa2 QaP Qq0 QaU QN QJ QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfJT:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
Lemma YfJU {F}(s t:state 64 F)ev rec: (forall k,List.In k YfJT ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall off,off<=232 ->Yl t ev off=Yl s ev off) ->Yjo s ev rec ->Yjo t ev rec.
Proof.
intros Keys Field((Ev&Cur& (w&Ew) &base&ht&cap&fp&sp&B&H&C&Rest) &Buf).
split;[unfold Ya7,YF,empty_word,Yg8|].
- rewrite !Keys by(cbn;tauto);split;[exact Ev|split;[exact Cur|split;[exists w;exact Ew|]]].
exists base,ht,cap,fp,sp;rewrite !Field by lia;exact(conj B(conj H(conj C Rest))).
- apply(Yjs s t ev);[apply Keys;cbn;tauto|intros i I;apply Field;unfold YnG in I;lia|exact Buf].
Qed.
Definition YfJV f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release").
Lemma YfJW f:YfJV f=true ->returning_memory_reader 6 f=true/\primitive_evm_safe_callee 6 f=true/\ List.forallb(fun k=>preserves_key k 7 f)YfJT=true.
Proof.
unfold YfJV;rewrite !Bool.orb_true_iff,!bool_decide_spec;intros[[->| ->]| ->];vm_compute;repeat split;reflexivity.
Qed.
Theorem YfJX {F}(s t:state 64 F)f(vs:list(panSem.v 64))(b:prog 64)ls rt r ev rec:YfJV f=true ->code s=Yi ->lookup_code Yi f vs=Some(b,(ls,rt)) ->evaluate(b,s)=(r,t) ->Yah r ->Yjo s ev rec ->Yjo t ev rec.
Proof.
intros Built C Found Run Flow;destruct(YfJW _ Built)as(Read&NoErr&K).
apply(YfJU s t ev rec).
- intros key I;exact(YbK key 7 f((proj1(List.forallb_forall _ _))K key I)vs b ls rt Found s t r C Run).
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+intros off _;unfold Yl;set(addr:=(ev+n2w off)%w).
exact(YdW1 b s(Yja addr(memory s addr))6 C f vs b ls rt Read Found s t rv(reached_root _ _)Run eq_refl).
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YkF 6 f NoErr vs b ls rt Found s t ex C Run).
Qed.
End QbCn.
Module QbCo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qa4 QaR QaH Qbq Qab QaF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX QdV FrameIterationWork.
Definition dispatch_edges:=Qaqz.dispatch_edges.
Example dispatch_iteration_route:unique_route dispatch_edges(invokes_name(strlit "op_dispatch"))YR Yz.
Proof. exact(@Qaqz.dispatch_iteration_route). Qed.
Lemma first_frame_edge {F} p q(s u:state 64 F):p<>q ->child_run(Seq p q)s p u ->Yj u=Yj s.
Proof. exact(Qaqz.first_frame_edge p q s u). Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):child_run(Dec k sh e p)s p u ->Yj u=Yj s.
Proof. exact(Qaqz.decl_frame_edge k sh e p s u). Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):child_run(If g p q)s t u ->Yj u=Yj s.
Proof. exact(Qaqz.if_frame_edge g p q t s u). Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):follows_route dispatch_edges YR s Yz t ->Yj t=Yj s.
Proof. exact(Qaqz.dispatch_route_frame s t). Qed.
End QbCo.
Module QbCp.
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
Import QT.
Open Scope N_scope.
Import QU QQ QZ Qao Qa3 Qoa Qa6 QaZ QJ QaM Qaj.
Import alignment.
Import Qar Qbu Qcl Qaa QJ.
Import SourceSemantics Parameters.
Import Qcn ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM QIL QCI Q0h Qa6 QaG Qbs QbE QiH QbCX Qcl Qbu Qae5 QQP QarR QarS.
Lemma YfJY {F}(s t:state 64 F)ev rec:YH ev ->YZ t -> (forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->expansion_memory s t ev ->Ya7 s ev rec ->Ya7 t ev rec.
Proof.
intros Fr(h&fp&top& (Hp&Fp&Top) &_&_&Start&Order&Roof&_)Keys(Heap&High) (Ev&Cur&Empty&Stack).
assert(Field:forall off,List.In off[8;16;168;176;232] ->Yl t ev off=Yl s ev off).
{ intros off I;unfold Yl;apply High;[destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;cbn in I;intuition lia. }
split;[unfold YF;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v&Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base&height&cap&old&sp&B&S&C&Le&Cap&Place&Bound&OldTop&_&_&_&Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as<-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.
Theorem YfJZ {F}(v out:state 64 F)ev rec amount val:mapped v ->YH ev ->YZ v ->Yae v ev ->Ya v(strlit "expand_by")amount ->w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64 ->Ya7 v ev rec ->evaluate(Ydc,v)=(Some(panSem.Return val),out) ->Ya7 out ev rec.
Proof.
intros Mv Ev Arena(fp&Fp&Floor&Length&Cap)Sz Safe Stack Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(YiI v out ev rec);[|exact Stack]. pose proof(YfIk v out _ Sz Expand)as E;change(Yx(Yj out)=Yx(Yj v));now rewrite E.
- pose proof Stack as(Active&_&_&_&_&_&f&sp&_&_&_&_&_&_&_&Sp&Fp' &Floor' &Ord&Below).
rewrite Fp in Fp';injection Fp' as<-.
apply(YfJY v out ev rec Ev(expansion_arenas v out val Mv Arena Expand)).
+intros key Key;exact(YdFa v out key val Key(proj1 Mv)Expand).
+set(base:=Y8(memory v)ev 24)in*;set(len:=Y8(memory v)ev 32)in*;set(cap:=Y8(memory v)ev 40)in*.
assert(B:Yl v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybt).
assert(L:Yl v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybt).
assert(C:Yl v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybt).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
*exact(Ye22 v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia)Expand).
*exact(Ye25 v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand).
+exact Stack.
Qed.
End QbCp.
Module QbCq.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ QgV Qb7 QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import SourceSemantics.
Import Qb7.
Local Opaque guestAst.
Import Q0J QQ QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import Q9c Qo3 QbCP.
Import QbCe Qsa ProtectedGlobal.
Section Handler.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Yg7 start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec:word 64.
Hypothesis Fr:YH ev.
Let P:=fun x:state 64 HostMemory.HostMemory=>Yjo x ev rec.
End Handler.
End QbCq.
Module QbCr.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq Qav QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QbCe.
Import lemmas.
Import Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker Qlo.
Import Qa4 QbCq.
Definition Ywy:=Yh guestFn_op_mcopy.
Definition YfJa(p:prog 64):=match p with|panLang.Call(Some(None,None))f[dst;src;Var Local n]=>bool_decide(f=strlit "memcpy") &&bool_decide(n=strlit "n") && (match dst with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end||match src with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end) |_=>false end.
Lemma YfJb p:YfJa p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold YfJa;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite !andb_true_iff;intros((E&_) &_);apply bool_decide_spec in E;subst;eauto. Qed.
Definition YfJc:=Eval vm_compute in grow_preparation 16(source_callees Ywy).
Definition YfJd:=Qb9.YdB YfJc.
Example mcopy_scope:forallb(YaF YfJa YfJd)(functions guestAst)=true/\ forallb(YaF(fun _=>false)YfJd)(functions guestAst)=true/\excludes_site(fun _=>false)YfJd Ywy=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example mcopy_lookup:FLOOKUP Yi(strlit "op_mcopy")=Some([],(Ywy,One)).
Proof. vm_compute;reflexivity. Qed.
End QbCr.
Module QbCs.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QbCe.
Import lemmas.
Import Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qa4 QbCq.
Definition YRX:prog 64:= (DecCall(strlit "mark")One(strlit "heap_mark") [] (DecCall(strlit "tmp")One(strlit "alloc") [(Var Local(strlit "n"))] (Seq(Call(Some(None, (None))) (strlit "memcpy") [(Var Local(strlit "tmp")); (Op asm.Add[(panLang.Load One(Op asm.Add[(Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (Var Local(strlit "s"))]); (Var Local(strlit "n"))]) (Seq(Call(Some(None, (None))) (strlit "memcpy") [(Op asm.Add[(panLang.Load One(Op asm.Add[(Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (Var Local(strlit "d"))]); (Var Local(strlit "tmp")); (Var Local(strlit "n"))]) (Call(Some(None, (None))) (strlit "heap_release") [(Var Local(strlit "mark"))]))))).
Definition YfJe(p:prog 64):=match p with|DecCall name _ f[]_=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=YRX) |_=>false end.
Lemma YfJf p:YfJe p=true ->p=YRX.
Proof. unfold YfJe;destruct p;try discriminate;match goal with|-context[match ?es with[]=>_|_=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_&E);now apply bool_decide_spec in E. Qed.
End QbCs.
Module QbCt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QT QJ Qaj QaU Qbn.
Open Scope N_scope.
Local Opaque evaluate.
Section local_rules.
Context {F:Type}(post:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->post s ->post t.
Lemma YfJg f args(s t:state 64 F)r: (forall b ls sh o u,QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(o,u) ->Yah o ->post u) ->evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->YaZ r ->post t.
Proof.
intros Fn E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|injection E as<- <-];exact(same u(set_locals(locals s)u)eq_refl(Fn _ _ _ _ _ Enter B I)).
- injection E as<- <-;match goal with|-post ?endp=>exact(same u endp eq_refl(Fn _ _ _ _ _ Enter B Flow))end.
Qed.
Lemma YfJh key sh f args tail(s t:state 64 F)r: (forall b ls rt,QJ.entry_call s f args b ls rt -> (forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaZ o ->post z) /\ (forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->post u)) ->evaluate(DecCall key sh f args tail,s)=(r,t) ->YaZ r ->post t.
Proof.
intros Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(Call b ls rt ltac:(exists vs;auto))as(Tail&Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as<- <-;match goal with|-post ?endp=>exact(same z endp eq_refl(Tail v u z o B Z Flow))end.
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with|-post ?endp=>exact(same u endp eq_refl(Raised exn u B))end.
Qed.
End local_rules.
End QbCt.
Module QbCu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QxR QAL QlG Qgu QQ QG QT Qah Qaw QJ.
Open Scope N_scope.
Definition YfJi(p:prog 64):=match p with|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")|_=>false end.
Lemma YfJj:Ydsf YfJi=true/\YfJi YsD=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfJk input ctxt s0 k en t pl rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yif start pl ->reached QG.entry_call start YsD en ->evaluate(YsD,en)=(Some(panSem.Return rv),t) ->forall a,w2n pl<=w2n a ->memory t a=memory en a.
Proof.
intros D start Dig At Run a Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct YfJj as(Checked&Mark).
destruct(Ydsh start en YfJi YsD M(Yac _ _ _ D) (YHh _ _ D)Checked Mark At)as(ws&Heap&Name&_).
apply(YeOu start en t ws rv M At Name Run).
exact(N.le_trans _ _ _(Dig ws Heap)Above).
Qed.
End QbCu.
Module QbCv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QdM QZ Qaa Qff QfX QbD Qac QeU QbK Qbn Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QdM Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadN QadP Qdu QadQ Qcn Qwi Qub Ql9 Qgz Qvi Q26 Qbc.
Lemma YfJl {F}(origin s t:state 64 F)ev rec a e r:YH ev ->w2n rec+104<=w2n ev ->eval s a=Some(ValWord(ev+n2w 0)%w) -> (forall v,eval s e=Some v ->exists w,v=ValWord w) ->YdO origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->YdO origin t ev rec.
Proof.
intros Fr Gap A Width((St&Bank&Rc) &Old)E;destruct St as(V&Cur&Empty&Stack).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YNp a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
assert(Fields:forall i,8<=i<=232 ->Yl t ev i=Yl s ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
assert(Watch:forall a,Ydz5 ev rec a ->memory t a=memory s a).
{ intros a0[(i&L& ->)|Hi];apply Keep;[left|right];rewrite Off by lia;[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
split;[split;[|split]|].
- unfold Ya7,YF,empty_word in*;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Rc as(ev' &rec' &E0&C0&_&Low&_&Tag);unfold YF in*;rewrite V in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
exists ev,rec;unfold YF;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Fld:forall i,i<64 ->Yl t rec i=Yl s rec i)by(intros;apply Watch;left;eauto).
destruct Tag as[Root|Safe];[left;now rewrite Fld by lia|right].
change(Y0E(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !Fld by lia.
- intros a0 W;rewrite Watch by exact(proj1 W);exact(Old a0 W).
Qed.
Lemma YfJm {F} root(start origin:state 64 F)ev rec(leaf:prog 64->bool)fuel:mapped start ->YH ev ->w2n rec+104<=w2n ev -> (forall p,leaf p=true ->Yej root start(fun x=>YdO origin x ev rec)p) ->forall p,Ye8(fun q=>leaf q||Yeh(effect_function YcP fuel)q) (YF1(effect_function YcP fuel))p=true ->Yej root start(fun x=>YdO origin x ev rec)p.
Proof.
intros M Fr Gap Special p Check.
set(P:=fun x=>YdO origin x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Ysj origin x y ev rec Eq)).
refine(YdC5 root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r y At(L&Seen)Run Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(Y1t q x y ev rec fuel r Old Mx Fr(proj1 L)(proj1(proj2 L))(proj2(proj2 L))Run Flow)|].
intros a A;exact(eq_trans(Ydz8 q x y ev rec fuel r Old Mx Fr Gap L Run Flow a(proj1 A))(Seen a A)).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(Ysj origin x z ev rec Eq L).
+refine(Yp0 root start P T YcP _ M fuel site f args Write Here).
intros q fn argv Eff Call x body ls rt r z At(L&Seen)Enter E Flow;split.
*exact(Ydz4 root start ev rec M Fr q fn argv Eff Call x body ls rt r z At L Enter E Flow).
*intros a W;exact(proj2(Ydz7 root start ev rec a(memory origin a)M Fr Gap(proj1 W)q fn argv Eff Call x body ls rt r z At(conj L(Seen a W))Enter E Flow)).
Qed.
Theorem YfJn {F} conditional(origin s t:state 64 F)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdO origin s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->YaZ r ->YdO origin t ev rec.
Proof.
intros M Fr Gap L Run Flow.
refine(YfJm _ s origin ev rec jump_dest_write 2 M Fr Gap _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
refine(YfJl origin x y ev rec _ _ res Fr Gap(YdJ x _ ev 0(proj1(proj1(proj1 Live))))_ Live E).
exact(YdC3 jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End QbCv.
Module QVj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU Qf6 QaF Qaz Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import QRI Ql9 QbCv Qxf.
Theorem YfJo {F} conditional(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w(YGL conditional))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YGL conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YdO s z ev rec).
{ intros z r Run Good;destruct(Ye1k conditional)as(Route&Look).
apply(YzY en z _ _ _(fun x=>YdO s x ev rec)r Route Look eq_refl M(fun x y=>Ysj s x y ev rec));[|exact Run|exact Good].
intros u o Body Flow;apply(YfJn conditional s(set_locals FEMPTY(dec_clock en))u ev rec o M Fr Gap(conj Live(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t(n2w(YGL conditional))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Keep);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(YdzF entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
End QVj.
Module Qvt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QaF Qaz Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp QbT Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qa4.
Import SourceSemantics.
Import QJg QVj Ql9.
Definition YfJp {F}(s t:state 64 F)k:=YbH s t k \/exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ Yq0(w2n b)=false/\w2n b<>86/\w2n b<>87.
Lemma YgW {F}(s:state 64 F)pc pc' (b b':word 8):eval s(Ybb(strlit "ev")0)=Some pc ->eval s(Ybb(strlit "ev")0)=Some pc' ->eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) ->eval(Ybj(YaX s)pc')Yaq=Some(ValWord(w2w b')) ->w2n b=w2n b'.
Proof.
intros P P' B B';rewrite P in P';injection P' as<-;rewrite B in B'.
assert(E:(w2w b:word 64)=w2w b')by(unfold ValWord in B';congruence).
change(n2w(w2n b)=n2w(w2n b'):>word 64)in E;apply(f_equal w2n)in E.
rewrite !w2n_n2w,!N.mod_small in E by(pose proof(w2n_lt b);pose proof(w2n_lt b');change(dimword 8)with 256 in*;change(dimword 64)with 18446744073709551616;lia);exact E.
Qed.
Lemma YfJq {F}(s t:state 64 F)ev rec k:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->YfDz s t k ->YfJp s t k \/YdO s t ev rec.
Proof.
intros M Fr Gap L Run Work[Clean|(pc&b&Pc&Fetch&Bad)];[left;now left|].
destruct(N.eq_dec(w2n b)86)as[Plain|N86];[|destruct(N.eq_dec(w2n b)87)as[Cond|N87]].
3:{left;right;exists pc,b;auto. }
all:destruct(YlZ s t k(proj1 M)Run Work)as[Clean|(p&u&byte&j&P&B&Call&W&End&Cost)];[left;now left|].
all:right;pose proof(YgW s pc p b byte Pc P Fetch B)as Eq.
all:change(eval(Ybj(YaX s)p)Yaq=Some(ValWord(n2w(w2n byte))))in B.
all:rewrite<-Eq in B;first[rewrite Plain in B;pose proof(YfJo false _ u ev rec B M Fr Gap L Call)as Live|rewrite Cond in B;pose proof(YfJo true _ u ev rec B M Fr Gap L Call)as Live].
all:exact(Ysj s u t ev rec(f_equal(@Yx F)End)Live).
Qed.
End Qvt.
Module QbCw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QZ Qaa QbK.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadP Qdu Qcn Qwi Qub Ql9 Qgz Qvi Qa3 Qf3.
Lemma YG3 {F}(s t:state 64 F)ev:YH ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->forall i,i<=232 ->Yl t ev i=Yl s ev i.
Proof. intros(Lo&Hi&_)Keep i H;apply Keep;rewrite Yo;[lia|change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia]. Qed.
Theorem Y8Z {F}(origin s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YdO origin s ev rec ->YdO origin t ev rec.
Proof.
intros Fr Gap G Keep(((V&Cur&Empty&Stack) &Bank&Rc) &Old).
destruct Rc as(ev' &rec' &E0&C0&_&Low&_&Tag);unfold YF in*;rewrite V in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
pose proof(YG3 s t ev Fr Keep)as Fields.
assert(R:forall i,i<64 ->Yl t rec i=Yl s rec i)by(intros;apply Keep;rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold Ya7,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold YF;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(Y0E(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i&I& ->)|Hi]_];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma YfJr {F}(s t:state 64 F)ev:YH ev -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->spendable t ev=spendable s ev.
Proof. intros Fr Keep;unfold spendable,Qa3.Ybn;rewrite !(YG3 s t ev Fr Keep)by lia;reflexivity. Qed.
End QbCw.
Module QbCx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU QmL QmY QZ Qaa QgP QadF Qty Qej Qao Qa6 Qa3 Qf3 Qex.
Lemma YfJs {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yg8 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;rewrite Yo by(pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=64 \/i=192 ->YdBi ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;apply YdC in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slots:forall i,i=64 \/i=192 ->Yl t ev i=Yl s ev i).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yl;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0z s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdBn s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbV5 s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YRt s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s). }
unfold spendable,Qa3.Ybn;now rewrite !Slots by auto.
Qed.
End QbCx.
Module QXE.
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
Import Qzk.
Open Scope N_scope.
Import QZ QN QT QU Qab.
Import FrameIterationWork Qex.
Import QvO Qc2 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qbm QQ Qaa Qam QBC QjF Qao Qa6 QaG.
Local Opaque evaluate Yi.
Lemma YfJt {F}(s t:state 64 F)ev amount rv:mapped s ->YH ev ->YF s ev ->Ya s(strlit "amount")amount ->evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n amount=spendable s ev.
Proof.
intros M Fr Ev Amt Run.
destruct(Yl s ev 64)as[before]eqn:R.
assert(D:memaddrs s(ev+n2w 64)%w)by(apply(Ycn _ _ _ M Fr);[lia|reflexivity]).
destruct(YX2 s t ev before amount rv Ev Amt(Ye4 _ ev _ _ Ev D R)Run)as(after&A&Used).
destruct(YI6 s t ev rv Ev Run)as(G&W).
assert(Keep:Yl t ev 192=Yl s ev 192).
{ apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold spendable,Qa3.Ybn;rewrite Keep,R;change(Yl t ev 64=panSem.Word after)in A;rewrite A;lia.
Qed.
Lemma YfJu {F}(s t:state 64 F)ev rv:YF s ev ->evaluate(Yh guestFn_pc_add,s)=(Some(panSem.Return rv),t) ->spendable t ev=spendable s ev.
Proof.
intros Ev Run;unfold spendable,Qa3.Ybn,Yl.
rewrite(proj1(YaT1 s t ev rv Ev Run)).
rewrite(proj1(YaT0 s t ev rv 192 ltac:(vm_compute;reflexivity)ltac:(discriminate)Ev Run));reflexivity.
Qed.
End QXE.
Module QzB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qe8 QlM QZ Qff QfX Qak QbD Qaq Qac QeU Qbn Qaj Qk1.
Local Opaque Yi guestAst evaluate dispatcher.
Import QsB Qcn ProtectedGlobal.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y5y)YSw=true.
Proof. vm_compute;reflexivity. Qed.
Import QLm QbCx QXE Qf3 Qa3 Qa6 QlM Qe8 QlW.
Definition YAm f:=existsb(fun k=>bool_decide(f=k))(map strlit["stack_push";"stack_pop";"pc_add"]).
Lemma YfJv {F} root(start:state 64 F)ev rec amount:mapped start ->YH ev ->forall site f args,YAm f=true ->YN site f args ->YcR root start(fun x=>Ya7 x ev rec/\spendable x ev=amount)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit(St&Bal)Enter Body Good.
apply existsb_exists in Check as(k&Member&Id);apply bool_decide_spec in Id;subst k.
assert(Effect:YcP f=true)by(destruct Member as[<-|[<-|[<-|[]]]];reflexivity).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Stz:Ya7 z ev rec).
{ exact(proj1(YEI root start x ev rec M Fr site f args Effect Here x p ls rt o z Visit(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Good)). }
split;[exact Stz|rewrite<-Bal].
set(en:=set_locals ls(dec_clock x))in Body;destruct St as(V&_&_&Stack).
destruct Member as[<-|[<-|[<-|[]]]].
- destruct(YEj x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YfJs en z ev o Mx Fr V Stack Width Body Good).
- assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YDO en ev 16 Mx Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YFR en z ev sp rv V Read Body)as(_&_&Keep).
unfold spendable,Qa3.Ybn,Yl;rewrite !Keep by(intro Eq;apply YdC in Eq;try reflexivity;discriminate).
reflexivity.
+pose proof(YQ0 en z tag ex(proj1 Mx)Body)as Eq.
unfold spendable,Qa3.Ybn,Yl;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
- assert(D:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+exact(YfJu en z ev rv V Body).
+change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(YBb(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_pc_add)eq_refl en z ex(proj1 Mx)Body).
Qed.
Theorem YfJw {F} stmt(s t:state 64 F)ev rec fuel r:Yeh(effect_function YAm fuel)stmt=true ->mapped s ->YH ev ->Ya7 s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->Ya7 t ev rec/\ spendable t ev=spendable s ev.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Ya7 x ev rec/\ spendable x ev=spendable s ev).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(St&Bal);split;[exact(YiI x y ev rec Eq St)|].
unfold spendable,Qa3.Ybn,Yl;rewrite(f_equal fst Eq:memory y=memory x);exact Bal. }
refine(Yvj stmt s P Transport _(Yp0 stmt s P Transport YAm _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live eq_refl)Run Flow).
exact(YfJv stmt s ev rec(spendable s ev)M Fr).
Qed.
End QzB.
Module QbCy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qad.
Import QaU Qac Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbb Qa6 Qy9.
Import SourceSemantics.
Import QAL Qaw Qah QlG Qa3.
Definition YfJx(p:prog 64):=match p with|DecCall mark _ f[] (DecCall tmp _ g[panLang.Const w]_)=>bool_decide(mark=strlit "mark") &&bool_decide(tmp=strlit "tmp") &&bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "alloc") &&bool_decide(w=n2w 32) |_=>false end.
Example calldata_buffer_observed:Ydsf YfJx=true/\YfJx YdC9=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfJy input ctxt s0 k s t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YdC9 s ->evaluate(YdC9,s)=(r,t) ->Yah r ->exists u z:state 64 HostMemory.HostMemory,mapped u/\globals u=globals s/\(forall a,scratchStart<=w2n a ->memory u a=memory s a) /\ evaluate(YdCB,u)=(r,z) /\Yx t=Yx z.
Proof.
intros D start Site Run Good.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct(Ydsh start s YfJx _ M0(Yac _ _ _ D)(YHh _ _ D) (proj1 calldata_buffer_observed)(proj2 calldata_buffer_observed)Site)as(ws&_&_&hp&Hp&_&Hi).
assert(Buf:exists(x last:state 64 HostMemory.HostMemory),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\ w2n hp+32<=w2n Yy/\evaluate(YdCA,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCC s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCE s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdV x u(w2n hp)32/\evaluate(YdCB,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCD x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCF x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
exists u,z;split;[exact Mu|split;[exact Gl|split;[|exact(conj Tail(eq_trans End Last))]]].
intros a High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia].
Qed.
End QbCy.
Module QT5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa Qff QfX Qak QbK QaF Qk1.
Local Opaque Yi guestAst evaluate dispatcher.
Import QsB Qcn ProtectedGlobal QbK.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y5y)YSw=true.
Proof. vm_compute;reflexivity. Qed.
Import QLm QXE Qf3 Qa3.
Import QzB QjF Qao Qa6 QfD QaFO FrameIterationWork QbT Qex QdF.
Definition YfJz(q:prog 64):=match q with panLang.Return _=>true|_=>false end.
Lemma YfK0 q:YfJz q=true ->exists a,q=panLang.Return a.
Proof. destruct q;cbn;intros H;try discriminate H;eauto. Qed.
Definition YfK1 fuel p:=match YbtN p with|Some(exist _(f,(_,q))_)=>if YfJz q then match FLOOKUP Yi f with|Some(_,(body,_))=>match YaTD body with|Some(exist _(w,tail)_)=>if Yeh(effect_function YAm fuel)tail then Some w else None|_=>None end|_=>None end else None|_=>None end.
Definition YfK2 fuel(b:word 8):=match Yge(w2w b:word 64)dispatcher with|Some(_,Some p)=>YfK1 fuel p|_=>None end.
Lemma YfK3 {F} f arg pc ls sh rest(s t:state 64 F)rv:code s=Yi ->lookup_code Yi f[ValWord arg]=Some(pc,(ls,sh)) ->evaluate(Seq(panLang.Call(Some(None,None))f[panLang.Const arg])rest,s)=(Some(panSem.Return rv),t) ->exists v u,evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\ evaluate(panLang.Call(Some(None,None))f[panLang.Const arg],s)=(None,set_locals(locals s)u) /\ evaluate(rest,set_locals(locals s)u)=(Some(panSem.Return rv),t).
Proof.
intros C L E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E|- *;cbn[evaluate_body extra.OPT_MMAP eval]in E|- *;rewrite C in E|- *;cbn[option.OPTION_BIND]in E|- *;rewrite L in E|- *.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E|- *.
destruct(evaluate(pc,_))as[[r|]u]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _);[discriminate E|];eauto.
Qed.
Lemma YfK4 {F} root(start:state 64 F)w tail(s t:state 64 F)ev rec rv: (forall(x u:state 64 F)v,reached root start tail x ->mapped x ->YH ev ->Ya7 x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->reached root start(YaTC(strlit "charge_gas")w tail)s ->mapped s ->YH ev ->Ya7 s ev rec ->evaluate(YaTC(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n w=spendable s ev.
Proof.
intros Static At M Fr(V&Cur&Empty&Stack)Run.
destruct(YfK3 _ _ _ _ _ _ s t rv(proj1 M)(YaTE w)Run)as(v&x&Charge&Prefix&End).
lazymatch type of Charge with evaluate(_,?st)=_=>set(en:=st)in Charge end.
assert(Amt:Ya en(strlit "amount")w)by(unfold en,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YfJt en x ev w v M Fr V Amt Charge)as Pay.
destruct(YI6 en x ev v V Charge)as(G&W).
set(paid:=set_locals(locals s)x)in End.
assert(Slots:forall i,In i[8;16;232] ->Yl paid ev i=Yl s ev i).
{ intros i In;apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;destruct In as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Placed:Ya7 paid ev rec).
{ change(globals paid=globals s)in G;unfold Ya7,YF,empty_word in*;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&sp&cap&fp&top&B&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;auto);rewrite G;auto. }
pose proof(Static paid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Prefix)) (YI _ en _ _ Charge M)Fr Placed End)as Eq.
rewrite Eq;exact Pay.
Qed.
Lemma YfK5 {F} w tail(s t:state 64 F)ev rec rv: (forall(x u:state 64 F)v,mapped x ->YH ev ->Ya7 x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->mapped s ->YH ev ->Ya7 s ev rec ->evaluate(YaTC(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n w=spendable s ev.
Proof. intros Pay;apply(YfK4(YaTC(strlit "charge_gas")w tail)s w tail s t ev rec rv);[intros x u v _;apply Pay|apply reached_root]. Qed.
Lemma YfK6 {F} fuel w tail(s t:state 64 F)ev rec rv:Yeh(effect_function YAm fuel)tail=true ->mapped s ->YH ev ->Ya7 s ev rec ->evaluate(YaTC(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n w=spendable s ev.
Proof.
intro Check;apply YfK5;intros x u v M Fr St E.
exact(proj2(YfJw tail x u ev rec fuel _ Check M Fr St E Logic.I)).
Qed.
Theorem YfK7 {F} fuel b price w(s t:state 64 F)ev rec:YfK2 fuel b=Some w ->mapped s ->YH ev ->Ya7 s ev rec ->Ys0 s t(opcode_returned b price) ->spendable t ev+w2n w=spendable s ev.
Proof.
intros Quote M Fr Stack(pc&z&rv&Pc&Fetch&Work&Run&End).
set(en:=YaY(Ybj(YaX s)pc)(w2w b))in Run.
unfold YfK2 in Quote;destruct(Yge _ _)as[[cost[p|]]|]eqn:R;try discriminate Quote.
destruct(YlE _ _ _ R en eq_refl)as(_&Route&_);rewrite Route in Run.
unfold YfK1 in Quote;destruct(YbtN p)as[[[f[args q]]Shape]|];[|discriminate Quote].
destruct(YfJz q)eqn:RetQ;[|discriminate Quote].
destruct(YfK0 _ RetQ)as(a& ->).
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn;[|discriminate Quote].
destruct(YaTD body)as[[[amount tail]Code]|];[|discriminate Quote].
destruct(Yeh _ tail)eqn:Static;[injection Quote as ->|discriminate Quote].
rewrite Shape in Run;destruct(Yrk _ _ _ _ _ _ Run)as(vs&body' &ls&sh' &v&u&Args&Look&Body&Ret).
assert(C:code en=Yi)by exact(proj1 M).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->;rewrite Code in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
pose proof(YfK6 fuel w tail entry u ev rec v Static M Fr Stack Body)as Pay.
cbn[snd]in Ret.
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _<-.
change(spendable(Yj t)ev+w2n w=spendable s ev);rewrite End;exact Pay.
Qed.
End QT5.
Module QbCz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qe8 QZ Qff QfX Qak QbK QaF Qmn Qk1.
Local Opaque Yi guestAst evaluate dispatcher.
Import QsB Qcn ProtectedGlobal QbK.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y5y)YSw=true.
Proof. vm_compute;reflexivity. Qed.
Import QLm Qf3 Qa3 Qe8.
Import QzB Qao Qa6 QfD FrameIterationWork QbT Qex.
Import QT5 QHJ QTY Qwz QaB QBA.
Lemma YfK8 {F} root(start:state 64 F)key sh tail(s t:state 64 F)ev rec rv:reached root start(DecCall key sh(strlit "stack_pop")[]tail)s ->mapped s ->YH ev ->Ya7 s ev rec ->evaluate(DecCall key sh(strlit "stack_pop")[]tail,s)=(Some(panSem.Return rv),t) ->exists x z:state 64 F,mapped x/\Ya7 x ev rec/\spendable x ev=spendable s ev/\spendable z ev=spendable t ev/\ reached root start tail x/\evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros At M Fr(V&Cur&Empty&St)Run;destruct(binding_return_frame _ _ _ _ _ root start s t rv At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&_&Pop&Site&Body& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YGv Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(YDO en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YFR en mid ev sp val V Read Pop)as(G&_&Cells).
pose proof(Yd9C en mid ev(Some(panSem.Return val))M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
exists x,last;split;[exact(YI _ en _ _ Pop M)|split].
- unfold Ya7,YF,empty_word in*;change(globals x=globals s)in G;rewrite G;auto.
- assert(Same:spendable mid ev=spendable s ev).
{ unfold spendable,Qa3.Ybn,Yl;rewrite !Cells by(intro Eq;apply YdC in Eq;try reflexivity;discriminate);reflexivity. }
split;[exact Same|split;[|exact(conj Site Body)]].
unfold YcU;repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;reflexivity.
Qed.
Lemma YfK9 {F} key sh tail(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Ya7 s ev rec ->evaluate(DecCall key sh(strlit "stack_pop")[]tail,s)=(Some(panSem.Return rv),t) ->exists x z:state 64 F,mapped x/\Ya7 x ev rec/\spendable x ev=spendable s ev/\spendable z ev=spendable t ev/\ evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros M Fr S Run;destruct(YfK8 _ s key sh tail s t ev rec rv(reached_root _ _)M Fr S Run)as(x&z&Mx&St&B&A&_&E);exists x,z;auto 7.
Qed.
Definition YfKA:=match Yh guestFn_op_blobhash with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Example blobhash_suffix_neutral:Yeh(effect_function YAm 3)YfKA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfKB {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Ya7 s ev rec ->evaluate(Yh guestFn_op_blobhash,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros M Fr Stack Run.
change(evaluate(DecCall(strlit "iv")(Comb[One;One;One;One])(strlit "stack_pop")[] (YaTC(strlit "charge_gas")(n2w 3)YfKA),s)=(Some(panSem.Return rv),t))in Run.
destruct(YfK9 _ _ _ s t ev rec rv M Fr Stack Run)as(x&z&Mx&Sx&Before&After&Rest).
rewrite<-Before,<-After;exact(YfK6 3(n2w 3)YfKA x z ev rec rv blobhash_suffix_neutral Mx Fr Sx Rest).
Qed.
Theorem YfKC {F} f body(b:word 8)price(s t:state 64 F)fee ev rec:routed_leaf(w2n b)=Some(Ykl f) ->lookup_code Yi f(@nil(panSem.v 64))=Some(body,(FEMPTY,One)) -> (forall(x u:state 64 F)rv,mapped x ->YH ev ->Ya7 x ev rec ->evaluate(body,x)=(Some(panSem.Return rv),u) ->spendable u ev+fee<=spendable x ev) ->mapped s ->YH ev ->Ya7 s ev rec ->Ys0 s t(opcode_returned b price) ->spendable t ev+fee<=spendable s ev.
Proof.
intros Route Fn Pay M Fr St(pc&z&rv&_&_&_&Run&End).
set(en:=YaY(Ybj(YaX s)pc)(w2w b))in Run.
unfold routed_leaf in Route;destruct(Yge _ _)as[[cost[p|]]|]eqn:R;try discriminate Route;injection Route as ->.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Run.
destruct(YaT6 f body en z rv(proj1 M)Fn Run)as(v&u&Body&Mem&G).
specialize(Pay(set_locals FEMPTY(dec_clock en))u v M Fr St Body);change(spendable(Yj t)ev+fee<=spendable s ev);rewrite End.
change(spendable z ev+fee<=spendable s ev);unfold spendable,Qa3.Ybn,Yl;rewrite Mem;exact Pay.
Qed.
Example blobhash_route:routed_leaf 73=Some(Ykl(strlit "op_blobhash")) /\ lookup_code Yi(strlit "op_blobhash")(@nil(panSem.v 64))=Some(Yh guestFn_op_blobhash,(FEMPTY,One)).
Proof. split;[vm_compute;reflexivity|]. unfold lookup_code.
assert(Fn:FLOOKUP Yi(strlit "op_blobhash")=Some([],(Yh guestFn_op_blobhash,One)))by(vm_compute;reflexivity).
rewrite Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YfKD {F}(s t:state 64 F)b price ev rec:w2n b=73 ->mapped s ->YH ev ->Ya7 s ev rec ->Ys0 s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte;apply(YfKC(strlit "op_blobhash") (Yh guestFn_op_blobhash)b price s t 3 ev rec);[rewrite Byte;exact(proj1 blobhash_route)|exact(proj2 blobhash_route)|].
intros x u rv M Fr St Body;rewrite(YfKB x u ev rec rv M Fr St Body);lia.
Qed.
End QbCz.
Module QbD0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qcn Qab Qaj QQ QT QN Qao Qaa QZ QbK QaG Qbn Qff QfX QJ QarA QarD QarJ QarG Qa3D QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfD QT5 QzB QLZ Qwf QEM Qf3 Qa3 QbCz QTY Qex.
Definition YfKE {F} ev rec amount(s:state 64 F):=Ya7 s ev rec/\spendable s ev=amount.
Lemma YfKF {F}(s t:state 64 F)ev rec amount:Yx t=Yx s ->YfKE ev rec amount s ->YfKE ev rec amount t.
Proof. intros Eq(St&Bal);split;[exact(YiI s t ev rec Eq St)|].
unfold spendable,Qa3.Ybn,Yl;rewrite(f_equal fst Eq:memory t=memory s);exact Bal. Qed.
Lemma YfKG {F}(s t:state 64 F)ev rec amount a b i j sp r:mapped s ->YH ev ->eval s a=Some(ValWord i) ->eval s b=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YfKE ev rec amount s ->evaluate(Ye0i a b,s)=(r,t) ->YaZ r ->YfKE ev rec amount t.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;unfold Ye0i in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|];apply(YfKF u _ ev rec amount eq_refl).
destruct Live as((Ev&Cur&Empty&base&h&cap&fp&top&B&H&C&Size&Limit&Low&Gap&Rest) &Balance).
rewrite Height in H;injection H as<-.
destruct(Ye0Y en u ev i j sp base cap v M Fr Ev eq_refl eq_refl Height B Gap Size FitsI FitsJ Body)as(G&W).
assert(Slots:forall i,i<280 ->Yl u ev i=Yl s ev i).
{ intros k Hi;apply W;right;rewrite Yo by(destruct Fr as(_&Max&_);change(w2n ev+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia);lia. }
change(globals u=globals s)in G.
split;[unfold Ya7,YF,empty_word in*;rewrite G;split;[exact Ev|split;[exact Cur|split;[exact Empty|]]]|].
+exists base,sp,cap,fp,top;rewrite !Slots by lia;rewrite G;auto 8.
+unfold spendable,Qa3.Ybn;rewrite !Slots by lia;exact Balance.
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(QlW.YBb(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Lemma YfKH {F} (exchange:bool)(s t:state 64 F)ev rec v:mapped s ->YH ev ->Ya7 s ev rec ->evaluate((if exchange then Ye1G else Ye0s),s)=(Some(panSem.Return v),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr St Body.
set(P:=@YfKE F ev rec(spendable s ev)).
assert(Tail:forall stmt x y r,In stmt[Ye0j;Ye14;Ye1D] ->mapped x ->YH ev ->P x ->evaluate(stmt,x)=(r,y) ->YaZ r ->P y).
{ intros stmt x y r In Mx Field(S&B)E Good.
assert(C:Yeh(effect_function YAm 1)stmt=true)by(destruct In as[<-|[<-|[<-|[]]]];reflexivity).
destruct(YfJw stmt x y ev rec 1 r C Mx Field S E Good)as(Sy&Eq);exact(conj Sy(eq_trans Eq B)). }
assert(Pt:P t).
{ destruct exchange.
all:first[refine(Ye1T ev rec P _ _ Tail _ s t _ M Fr(conj St eq_refl)Body Logic.I)|refine(Ye1O ev rec P _ _ Tail _ s t _ M Fr(conj St eq_refl)Body Logic.I)].
all:first[exact(fun x(S:P x)=>proj1 S)|exact(fun x y=>YfKF x y ev rec _)|exact(fun x y a b i j sp r=>YfKG x y ev rec _ a b i j sp r)]. }
exact(proj2 Pt).
Qed.
Theorem YfKI {F} exchange(s t:state 64 F)b price ev rec:w2n b=YMz exchange ->mapped s ->YH ev ->Ya7 s ev rec ->Ys0 s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte;destruct(Ye1r exchange)as((cost&R) &Fn).
apply(YfKC(Ye1p exchange)(Ye1q exchange)b price s t 3 ev rec); [unfold routed_leaf;rewrite Byte,R;reflexivity|exact Fn|].
intros x u rv M Fr St Body.
assert(Run:evaluate(YaTC(strlit "charge_gas")(n2w 3)(if exchange then Ye1G else Ye0s),x)=(Some(panSem.Return rv),u))by(destruct exchange;exact Body).
pose proof(YfK5(n2w 3)_ x u ev rec rv(fun a z v=>YfKH exchange a z ev rec v)M Fr St Run)as Eq.
change(spendable u ev+3=spendable x ev)in Eq;lia.
Qed.
End QbD0.
Module QbD1.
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
Import SourceSemantics.
Import QJ Qaf QG QT QN Qag QaW Qdh Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QPB QlC Qbg QcH Qaq QJ Qq0 Qbw QaU.
Definition YfKJ(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "track_ancestor_access")|_=>false end.
Definition YfKK f:=YeWQ f&&negb(bool_decide(f=strlit "op_blockhash") ||bool_decide(f=strlit "op_dispatch")).
Example ancestor_after_init:forallb(cut_entry Yea YfKJ YfKK)(functions guestAst)=true/\ Yfu Yea YfKJ YfKK QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfKL input ctxt s0 k site args x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YN site(strlit "track_ancestor_access")args ->exists bs,FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.
Proof.
intros D start At Here;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:Yfu Yea YfKJ YfKK site=false).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(Yfz _ _ _(proj1 ancestor_after_init)_ _ _ _ C(proj2 ancestor_after_init)Bad At)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTf input ctxt s0 k st D Reach)as(hp&Heap&Hi&bs&tab&B&_&_&Gap&Fit&_).
exists bs;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(YJ _ _ C _ _ Reach)(proj2 block_pointer_after_init)From));exact B|change(w2n Yy)with scratchStart in Hi;lia].
Qed.
Theorem YfKM input ctxt s0 k x site args p ls rt r z:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YN site(strlit "track_ancestor_access")args ->QJ.entry_call x(strlit "track_ancestor_access")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros D start At Site Enter Run Good.
destruct(YfKL input ctxt s0 k site args x D At Site)as(bs&B&Fit).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Fn Look)as(off&_&Of& ->);set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- split;[exact(proj1(Ycuk en z bs off(n2w scratchStart)ret B Of ltac:(change(w2n(n2w scratchStart:word 64))with scratchStart;lia)Run))|].
intros a A;exact(proj2(Ycuk en z bs off a ret B Of ltac:(lia)Run)).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yk6 _(YkF 6) (Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run).
Qed.
End QbD1.
Module QbD2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qad.
Import QaU Qaf.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadP Qdu Qwi Qub Qgz.
Import SourceSemantics.
Import QxR QbCT QbC8 QAL Qeq QlG Qq0 Qah Qaw.
Inductive workspace_arithmetic:=divide_words|multiply_mod|add_mod|blob_price.
Definition arithmetic_kernel op:=Yh(match op with divide_words=>guestFn_u256_divmod|multiply_mod=>guestFn_u256_mulmod|add_mod=>guestFn_u256_addmod|blob_price=>guestFn_calculate_blob_gas_price end).
Definition YfKN(p:prog 64):=match p with|Seq(If _(panLang.Return(panLang.RStruct _))panLang.Skip) (DecCall _ _ name _ _)=>(bool_decide(name=strlit "u256_lt") ||bool_decide(name=strlit "u256_add_carry")) |Seq(If _(panLang.Return(panLang.RStruct _))panLang.Skip) (Dec _ _(Op _[Var Global key;_])_)=>bool_decide(key=Yib) |DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential") |_=>false end.
Example arithmetic_head_checked:Ydsf YfKN=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfKO wide:YfKN(arithmetic_kernel wide)=true.
Proof. destruct wide;reflexivity. Qed.
Theorem YfKP input ctxt s0 k wide s t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(arithmetic_kernel wide)s ->evaluate(arithmetic_kernel wide,s)=(r,t) ->Yah r ->globals t=globals s/\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(Ydsh start s YfKN _ M(Yac _ _ _ D)(YHh _ _ D)arithmetic_head_checked(YfKO wide)At)as(ws&_&Ws&hp&_&Fit&Hi).
split.
- apply fmap_eq_flookup;intro key.
exact(YbN key _(YbK key 8)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t r C Run).
- intros a Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+assert(Fits:w2n ws+640<=w2n a)by(change(w2n Yy)with scratchStart in Hi;lia).
destruct wide;[exact(YfHc false start s t ws a rv M At Ws Fits Run)|exact(YfHc true start s t ws a rv M At Ws Fits Run)|exact(YfIV start s t ws a rv M At Ws Fits Run)|exact(YeOu start s t ws rv M At Ws Run a Fits)].
+change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkF 14)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t _ C Run).
Qed.
End QbD2.
Module QL8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import Qff Qak QbD Qaq QaU Qac Qaf QeU Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadP Qdu Qwi Qub Ql9 Qgz.
Import SourceSemantics.
Import QbD1 QbD2 QbCw Qah QbW Ql9.
Definition YfKQ f:=if bool_decide(f=strlit "u256_divmod")then Some divide_words else if bool_decide(f=strlit "u256_mulmod")then Some multiply_mod else if bool_decide(f=strlit "u256_addmod")then Some add_mod else if bool_decide(f=strlit "calculate_blob_gas_price")then Some blob_price else None.
Definition YfKR f:=bool_decide(f=strlit "track_ancestor_access") ||match YfKQ f with Some _=>true|_=>false end.
Lemma YfKS f op:YfKQ f=Some op ->exists ps rt,FLOOKUP Yi f=Some(ps,(arithmetic_kernel op,rt)).
Proof.
unfold YfKQ;repeat match goal with|-context[if bool_decide ?T then _ else _]=>destruct(bool_decide T)eqn:? end;try discriminate;intro H;injection H as<-;match goal with E:bool_decide(_=_)=true|- _=>apply bool_decide_spec in E;subst f end;vm_compute;eauto.
Qed.
Theorem YfKT input ctxt s0 k root origin(P:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root origin -> (forall x z,globals z=globals x ->(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->P x ->P z) ->forall site f args,YfKR f=true ->YN site f args ->YcR root origin P site f args.
Proof.
intros D start Root Transfer site f args Selected Here x p ls rt r z At Prior Enter E Flow.
unfold YfKR in Selected;apply orb_true_iff in Selected as[Ancestor|Selected].
{ apply bool_decide_spec in Ancestor;subst f;destruct(YfKM input ctxt s0 k x site args p ls rt r z D(reached_trans _ _ _ _ _ _ Root At)Here Enter E Flow)as(G&W);exact(Transfer x z G W Prior). }
destruct(YfKQ f)as[op|]eqn:Kind;[|discriminate].
destruct(YfKS _ _ Kind)as(ps&sh&Fn).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Root At))as C.
pose proof Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Body:reached QG.entry_call start(arithmetic_kernel op)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter. }
destruct(YfKP input ctxt s0 k op _ z r D Body E Flow)as(G&W).
exact(Transfer x z G W Prior).
Qed.
Definition YfKU f:=YcP f||YfKR f.
Definition Y2l op:=Yxy YfKU 5 op.
Example arithmetic_bank_bytes:forallb(fun n=>Y2l(n2w n))[4;5;6;7;8;9;74;64]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfKV input ctxt s0 k s z ev rec op r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start dispatcher s ->Y2l op=true ->Ya s(strlit "op")op ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(dispatcher,s)=(r,z) ->Yah r ->YdO s z ev rec.
Proof.
intros D start At Check Arg Fr Gap Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x=>YdO s x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Ysj s x y ev rec Eq)).
refine(Yd8r dispatcher s P T YfKU _ Ms 5 op s z r Check Arg(reached_root _ _) (conj Live(fun _ _=>eq_refl))Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- intros x body ls rt o y Visit(Placed&Seen)Entry Body Good0;split.
+exact(Ydz4 dispatcher s ev rec Ms Fr site f args Eff Here x body ls rt o y Visit Placed Entry Body Good0).
+intros a W;exact(proj2(Ydz7 dispatcher s ev rec a(memory s a)Ms Fr Gap(proj1 W)site f args Eff Here x body ls rt o y Visit(conj Placed(Seen a W))Entry Body Good0)).
- exact(YfKT input ctxt s0 k dispatcher s P D At(fun x z=>Y8Z s x z ev rec Fr Gap)site f args Ws Here).
Qed.
End QL8.
Module QbD3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qff QfX Qac QbK Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadP Qdu Qcn Qwi Qub Qgz Q26.
Import SourceSemantics.
Import QL8 QbCw Qah QzB Qf3 Qa3 QbD0 QT5 QbCz QfD.
Definition YfKW:=Ye8(Yeh(effect_function YAm 2))(effect_function YfKR 5).
Lemma YfKX input ctxt s0 k p s t ev rec v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start p s ->YfKW p=true ->YH ev ->Ya7 s ev rec ->evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev=spendable s ev.
Proof.
intros D start At Check Fr Live Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=@YfKE HostMemory.HostMemory ev rec(spendable s ev)).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(YfKF x y _ _ _ Eq)).
assert(W:forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y).
{ intros x y G Keeps((V&Cur&Empty&Stack) &Bal);split;[|rewrite(YfJr x y ev Fr Keeps);exact Bal].
unfold Ya7,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !(YG3 x y ev Fr Keeps)by lia;now rewrite G. }
refine(proj2(YdC5 p s P T _ _ _(Yp0 p s P T YfKR(YfKT input ctxt s0 k p s P D At W)Ms 5)Ms p Check s _ t(reached_root _ _) (conj Live eq_refl)Run I)).
intros q Ch x r y Visit(St&Bal)E Flow;destruct(YfJw q x y ev rec 2 r Ch(path_mapped _ _ _ _ Ms Visit)Fr St E Flow)as(A&B);split;[exact A|congruence].
Qed.
Definition YfKY(p:prog 64):option {ksq:varname*shape*prog 64|p=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)}:=match p as q return option {ksq|q=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)} with|DecCall k sh f[]tail=>match decide(f=strlit "stack_pop")with|left E=>Some(exist _(k,sh,tail)(f_equal(fun name=>DecCall k sh name[]tail)E))|right _=>None end|_=>None end.
Fixpoint workspace_charge_quote depth p:option(word 64):=match YaTD p with|Some(exist _(w,tail)_)=>if YfKW tail then Some w else None|None=>match depth,YfKY p with S n,Some(exist _(_,tail)_)=>workspace_charge_quote n tail|_,_=>None end end.
Theorem YfKZ input ctxt s0 k depth:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in forall p s t v ev rec fee,reached QG.entry_call start p s ->workspace_charge_quote depth p=Some fee ->YH ev ->Ya7 s ev rec ->evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev+w2n fee=spendable s ev.
Proof.
intros D start;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
induction depth as[|n IH];intros p s t v ev rec fee At Check Fr St Run;pose proof(path_mapped _ _ _ _ M At)as Ms;cbn[workspace_charge_quote]in Check;destruct(YaTD p)as[[[w tail]Shape]|]eqn:C;try discriminate Check.
1,2:destruct(YfKW tail)eqn:Neutral;[|discriminate Check];injection Check as<-;subst p;refine(YfK4 _ start w tail s t ev rec v _ At Ms Fr St Run);intros x u rv Reach _ Fm Sx E;exact(YfKX input ctxt s0 k tail x u ev rec rv D Reach Neutral Fm Sx E).
destruct(YfKY p)as[[[[key sh]tail]Shape]|];[|discriminate Check];subst p.
destruct(YfK8 _ start key sh tail s t ev rec v At Ms Fr St Run)as(x&z&Mx&Sx&Before&After&Reach&Body).
rewrite<-Before,<-After;exact(IH tail x z v ev rec fee Reach Check Fr Sx Body).
Qed.
End QbD3.
Module QNz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qff QfX QbD Qaq QaU Qac QeU QbK Qbn Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbb Qa6 Qcn Qy9.
Import SourceSemantics.
Import Qah QbCw Ql9 QzB Qf3 Qa3.
Import QbCy QbD Qbc QVu QaZ QmO QbD0 QT5 QbCz QbCv FrameIterationWork QfD.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(YdC9,s)<>(None,t).
Proof.
intro E;unfold YdC9 in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YbUo _ _ _ _ _ s t E)as(vs&p&ls&rt&v&u&z&_&_&_&E1&_).
destruct(YbUo _ _ _ _ _ _ _ E1)as(vs2&p2&ls2&rt2&v2&u2&z2&_&_&_&E2&_).
destruct(Ya2 _ _ _ _ E2)as(mid&_&E3).
destruct(YbUo _ _ _ _ _ _ _ E3)as(vs3&p3&ls3&rt3&v3&u3&z3&_&_&_&E4&_).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(YapX p eq_refl u z3 E4)end.
Qed.
Definition YfKa:=match Yh guestFn_op_calldataload with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma YfKb input ctxt s0 k(P:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall x y,Yx y=Yx x ->P x ->P y) -> (forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) -> (forall u z r,mapped u ->P u ->evaluate(YdCB,u)=(r,z) ->Yah r ->P z) ->Yej QG.entry_call start P YfKa.
Proof.
intros D start Same Scratch Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply YbN8;[exact Same|].
apply YbN9;[exact Same| |].
- intros x body ls rt r z At Px Enter Run Flow;destruct Enter as(vs&_&Look&_);pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;apply(Same x z);[exact(Yb3 5(strlit "sat_word")eq_refl vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)Run)|exact Px].
- change(Yej QG.entry_call start P YdC9).
intros x r y At Px Run Flow;destruct r as[o|];[|exfalso;exact(calldata_suffix_exits _ _ Run)].
destruct(YfJy input ctxt s0 k x y(Some o)D At Run Flow)as(u&z&Mu&Gu&Wu&Push&End).
exact(Same z y End(Tail u z _ Mu(Scratch x u Gu Wu Px)Push Flow)).
Qed.
Import Qwi Qub Qgz QPj Ql9 Qdu QadR Qff QfX.
Lemma YkU {F} root(start origin:state 64 F)ev rec site f args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YcP f=true ->YN site f args ->YcR root start(fun x=>YdO origin x ev rec)site f args.
Proof.
intros M Fr Gap Eff Here x body ls rt r y Visit(Placed&Seen)Entry Body Good;split.
- exact(Ydz4 root start ev rec M Fr site f args Eff Here x body ls rt r y Visit Placed Entry Body Good).
- intros a W;exact(proj2(Ydz7 root start ev rec a(memory origin a)M Fr Gap(proj1 W)site f args Eff Here x body ls rt r y Visit(conj Placed(Seen a W))Entry Body Good)).
Qed.
Lemma YfKc input ctxt s0 k origin ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->w2n rec+104<=w2n ev ->Yej QG.entry_call start(fun x=>YdO origin x ev rec)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>YdO origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Ord:forall p,Yeh(effect_function YcP 2)p=true ->Yej QG.entry_call start P p).
{ intros p Ch. apply(YfJm _ start origin ev rec(fun _=>false)2 M Fr Gap ltac:(intros q H;discriminate H)).
apply YdCG;exact Ch. }
apply YbN9;[exact(fun s t=>Ysj origin s t ev rec)| |].
- apply(YkU _ start origin ev rec _(strlit "stack_pop") []M Fr Gap eq_refl);split;reflexivity.
- apply YbN6.
+apply Ord;vm_compute;reflexivity.
+refine(YfKb input ctxt s0 k P D(fun x y=>Ysj origin x y ev rec) (fun x y=>Y8Z origin x y ev rec Fr Gap)_).
intros u z r Mu Seen Push Good;apply(YfJm _ u origin ev rec(fun _=>false)2 Mu Fr Gap ltac:(intros q H;discriminate H)YdCB ltac:(apply YdCG;vm_compute;reflexivity)u r z(reached_root _ _)Seen Push).
*destruct r;exact Good||contradiction.
Qed.
Lemma YfKd input ctxt s0 k s t ev rec rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_calldataload)s ->mapped s ->YH ev ->Ya7 s ev rec ->evaluate(Yh guestFn_op_calldataload,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=YaTC(strlit "charge_gas")(n2w 3)YfKa).
change(evaluate(DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(YfK8 _ start _ _ fee s t ev rec rv At M Fr St E)as(x&z&Mx&Sx&Bs&Bt&Site&Body).
rewrite<-Bs,<-Bt;refine(YfK4 _ start(n2w 3)YfKa x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@YfKE HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps((V&Cur&Empty&Stack) &Bal);split;[|rewrite(YfJr x1 x2 ev Fr Keeps);exact Bal].
unfold Ya7,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !(YG3 x1 x2 ev Fr Keeps)by lia;now rewrite G. }
refine(proj2(YfKb input ctxt s0 k P D(fun x z=>YfKF x z _ _ _)Scratch _ y _ u Reach(conj Sy eq_refl)End I)).
intros w last r Mw(Sw&Bal)Push Good;assert(Flow:YaZ r)by(destruct r;exact Good||contradiction).
destruct(YfJw YdCB w last ev rec 2 r ltac:(vm_compute;reflexivity)Mw Fr Sw Push Flow)as(A&B);split;[exact A|congruence].
Qed.
End QNz.
Module Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU Qf6 QaF Qaz Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qa4.
Import SourceSemantics.
Import QRI Ql9 QL8 QgH.
Lemma Y7U {F}(s t:state 64 F)ev rec op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->YdO s z ev rec) ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=YaY s op)in*.
destruct(YaB YE Yz s)as(grade&W).
destruct(Yg2 s t op grade(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Keep);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(YdzF entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
Theorem YU9 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Y2l op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros D start Root GoodOp Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(YiG _ start s t op(proj1 M)Root Fetch Call)as Reach.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YdO s z ev rec).
{ intros z r Run Good;exact(YfKV input ctxt s0 k en z ev rec op r D Reach GoodOp eq_refl Fr Gap Live Run Good). }
exact(Y7U s t ev rec op Fetch M Fr Gap Action Call).
Qed.
End Qzq.
Module QlF.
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
Import Qbb QT QU Qao QaB QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qa6 QuX QbZ.
Import QcR Qab QbT.
Import FrameIterationWork Qcp.
Lemma YCr {F}(s t:state 64 F)k other:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->YbH s t other ->YbH s t k.
Proof.
intros C E W(w&end_&cost&Selected&Yes&_).
destruct(Yahw _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YPR _ _ _ _ _ Body B)as(mid&j&h&Sel&J&Finish&H& ->).
change(evaluate(YeC,YaX s)=(None,mid))in Sel.
rewrite Sel in Selected;injection Selected as<-.
destruct(Yahx _ _ _ Sel J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- exists mid,fin,h;split;[exact Sel|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
- assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yai2(Ybj(YaX s)pc)u n C Call N).
unfold Ybj,YaX;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Yes with Ya ?last _ _=>assert(Dl:Ya last(strlit "done")(n2w 0))end.
{ unfold YcU,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold Ya in Yes,Dl;rewrite Dl in Yes;discriminate Yes.
Qed.
End QlF.
Module QlQ.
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
Import Qbb QT Qao QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaz Qa6 QuX QbZ.
Import QaF QcR Qab QbT QaZ.
Import FrameIterationWork.
Import QJ Qzw QlF Qcp.
Lemma Ykn {F} root(start s t:state 64 F)k pc:code s=Yi ->reached root start YR s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->~YbH s t k ->eval s(Ybb(strlit "ev")0)=Some pc ->reached root start Yz(Ybj(YaX s)pc).
Proof.
intros C At Run Work Other Pc;pose proof Run as E.
destruct(YbMv _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya2 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start YeC(YaX s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMw _ _ _ _ Visit Left)as[(D&Data)|(p&u&P0&Path&Call&End)].
- exfalso;apply Other;destruct(YaB YE Ybo mid)as(j&Cost).
apply(YCr s _ k(12+j)C Run Work).
exists mid,fin,j;split;[exact Left|split;[exact D|split;[exact Data|split;[exact Right|split;[exact Cost|split;[reflexivity|auto]]]]]].
- change(eval s(Ybb(strlit "ev")0)=Some p)in P0;rewrite Pc in P0;injection P0 as<-;exact Path.
Qed.
End QlQ.
Module QbD4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qac QaF Qaz Qap.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadP Qdu Qcn Qwi Qub Qgz.
Import SourceSemantics.
Import QbD3 QlQ Qcp Qex QbT Qf3 Qa3 Qwz QfD QC7 QgH QuN Qah QaA.
Definition YfKe(n:N):=match n with 4=>guestFn_op_div|5=>guestFn_op_sdiv|6=>guestFn_op_mod|7=>guestFn_op_smod|8=>guestFn_op_addmod|64=>guestFn_op_blockhash|74=>guestFn_op_blobbasefee|_=>guestFn_op_mulmod end.
Definition YfKf(n:N):=strlit(match n with 4=>"op_div"|5=>"op_sdiv"|6=>"op_mod"|7=>"op_smod"|8=>"op_addmod"|64=>"op_blockhash"|74=>"op_blobbasefee"|_=>"op_mulmod" end).
Definition YfKg(n:N):word 64:=if n<=?7 then n2w 5 else if n=?74 then n2w 2 else if n=?64 then n2w 20 else n2w 8.
Lemma YfKh n:In n[4;5;6;7;8;9;74;64] -> (exists cost,Yge(n2w n)dispatcher=Some(cost,Some(Ykl(YfKf n)))) /\ FLOOKUP Yi(YfKf n)=Some([],(Yh(YfKe n),One)) /\ workspace_charge_quote 3(Yh(YfKe n))=Some(YfKg n) /\ 1<=w2n(YfKg n).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]. all:split;[vm_compute;eexists;reflexivity|split;[vm_compute;reflexivity|split;vm_compute;reflexivity||discriminate]].
Qed.
Lemma YfKi {F} root(start s t:state 64 F)f body rv:code s=Yi ->FLOOKUP Yi f=Some([],(body,One)) ->reached root start(Ykl f)s ->evaluate(Ykl f,s)=(Some(panSem.Return rv),t) ->reached root start body(set_locals FEMPTY(dec_clock s)).
Proof.
intros C Fn At Run;pose proof(Yxw _ _ Fn)as L.
assert(Tick:clock s<>0).
{ destruct(YdA _ _ _ _ _(Ynh(panLang.Call(Some(None,None))f[])eq_refl)Run)as(u&Call&_).
exact(YerG _ _ _ s u Call). }
eapply reached_child;[exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))|].
assert(Enter:QJ.entry_call s f[]body FEMPTY One)by(exists[];split;[reflexivity|rewrite C;auto]).
exact(called_run _ _ _ _ _ _ _ Enter).
Qed.
Lemma YfKj input ctxt s0 k(b:word 8)price s t j ev rec f p:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->~YbH s t j -> (exists cost,Yge(w2w b:word 64)dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(p,One)) -> (forall x u rv,reached QG.entry_call start p x ->mapped x ->Ya7 x ev rec ->evaluate(p,x)=(Some(panSem.Return rv),u) ->spendable u ev+1<=spendable x ev) ->YH ev ->Ya7 s ev rec ->Ys0 s t(opcode_returned b price) ->spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other(cost&R)Fn Pay Fr St(pc&z&rv&Pc&Fetch&Grade&Body&End).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Ykn _ start s t j pc(proj1 Ms)At Run Work Other Pc)as Caller.
destruct(YlZ s t j(proj1 Ms)Run Work)as[Clean|(pc2&u&byte&h&P0&B0&Call&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-;set(a:=Ybj(YaX s)pc)in*;set(en:=YaY a(w2w b))in*.
pose proof(YiG _ start a u(w2w b)(proj1 Ms)Caller Fetch Call)as Dispatch.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Body.
pose proof(YfKi _ start en z _ _ rv(proj1 Ms)Fn Leaf Body)as Inner.
destruct(YaT6 _ _ en z rv(proj1 Ms) (Yxw _ _ Fn)Body)as(v&last&E&Mem&G).
pose proof(Pay _ last v Inner Ms St E)as Debit.
change(spendable(Yj t)ev+1<=spendable s ev);rewrite End;change(spendable z ev+1<=spendable s ev).
unfold spendable,Qa3.Ybn,Yl;rewrite Mem;exact Debit.
Qed.
Theorem YfKk input ctxt s0 k b price s t j ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->~YbH s t j ->In(w2n b)[4;5;6;7;8;9;74;64] ->YH ev ->Ya7 s ev rec ->Ys0 s t(opcode_returned b price) ->spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Member Fr.
destruct(YfKh _ Member)as(Route&Fn&Quote&Pos).
apply(YfKj input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other Route Fn);[|exact Fr].
intros x u rv Inner M St E;pose proof(YfKZ input ctxt s0 k 3 D _ x u rv ev rec _ Inner Quote Fr St E);lia.
Qed.
End QbD4.
Module QOA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QbD QaU QaF Qaz Qap.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn Qcp Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qa4.
Import SourceSemantics.
Import QRI Ql9 Qxf QgH QNz Qzq QbD4 QfD QuN QC7 Qf3.
Example calldata_nullary_route: (exists cost,Yge(n2w 53)dispatcher=Some(cost,Some(Ykl(strlit "op_calldataload")))) /\ FLOOKUP Yi(strlit "op_calldataload")=Some([],(Yh guestFn_op_calldataload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.
Lemma YfKl {F}(s t:state 64 F)f r:evaluate(Ykl f,s)=(r,t) ->Yah r ->clock s<>0.
Proof.
intros Run Good Zero;unfold Ykl in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code(code s)f[])as[[p[ls sh]]|]in Run;[rewrite Zero in Run|];injection Run as<- <-;contradiction.
Qed.
Import QbD.
Theorem YfKm input ctxt s0 k s t ev rec(op:word 64)f body:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) ->Yej QG.entry_call start(fun x=>YdO s x ev rec)body ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
apply(Y7U s t ev rec op Fetch M Fr Gap);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzY en z _ _ _(fun x=>YdO s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ysj s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(conj Live(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.
Theorem YfKn input ctxt s0 k s t ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 53)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros D start;destruct calldata_nullary_route as(R&Fn).
intros Site Fetch M Fr Gap;exact(YfKm input ctxt s0 k s t ev rec _ _ _ D R Fn(YfKc input ctxt s0 k s ev rec D Fr Gap)Site Fetch M Fr Gap).
Qed.
Theorem YfKo input ctxt s0 k b price s t j ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->~YbH s t j ->w2n b=53 ->YH ev ->Ya7 s ev rec ->Ys0 s t(opcode_returned b price) ->spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Byte Fr;destruct calldata_nullary_route as(Route&Fn).
assert(R:exists cost,Yge(w2w b:word 64)dispatcher=Some(cost,Some(Ykl(strlit "op_calldataload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;exact Route. }
apply(YfKj input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other R Fn);[|exact Fr].
intros x u rv Reach M St E;pose proof(YfKd input ctxt s0 k x u ev rec rv D Reach M Fr St E);lia.
Qed.
End QOA.
Module QbD5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal Qad.
Import QZ Qaa QfX QaU QeU Qbn Qaj.
Import Qkj QbAh QdM.
Import QDC Qkt Qa3 QPj QjT Qbq QaR Qa4 QLZ Qwf QlW QbAi QM2 QM9 QME QOI Qa6 Qom Qwi Qgz Qub Qbb QQ Qat QAt QgC QUg Qbz QaS QaY Q0W Q23 Q3a Qag QK7 QbW Qff QEM Ql9 QRI Qe0 Qf6 QaF Qap Qaz QdU Q29 QVr QU2 QeC Qma QfC.
Open Scope N_scope.
Definition xinvQ {F}(Q:word 64->N->Prop)(ev rec:word 64)tail l(x:state 64 F):=xinv ev rec tail l x/\segQ Q x ev.
Lemma segQ_mem {F}(Q:word 64->N->Prop)(x y:state 64 F)ev:memory y=memory x ->segQ Q x ev ->segQ Q y ev.
Proof.
intros Mem Sq b len(tab&keys&nodes&ord&cap&T&K&N&O&C&R);apply Sq.
unfold Yl in*;rewrite Mem in T,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold Yl;auto 10.
Qed.
Lemma xinvQ_data {F}(Q:word 64->N->Prop)(x y:state 64 F)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->xinvQ Q ev rec tail l x ->xinvQ Q ev rec tail l y.
Proof. intros N D A(X&S);exact(conj(Ygk x y root stack ev rec tail l N D A X)(segQ_mem Q x y ev(f_equal fst D)S)). Qed.
  Lemma segQ_five {F}(Q:word 64->N->Prop)(s t:state 64 F)ev tab:Yl s ev 136=panSem.Word tab ->memory t(ev+n2w 136)%w=memory s(ev+n2w 136)%w -> (forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->segQ Q s ev ->segQ Q t ev.
Proof. intros T K Kh Sq b len R;exact(Sq b len(YCc s t ev tab b len T K Kh R)). Qed.
  Lemma segQ_scratch {F}(Q:word 64->N->Prop)(s t:state 64 F)ev rec:YcF s ev rec ->YH ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->segQ Q s ev ->segQ Q t ev.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&T&_&(O1&O2&O3&O4&O5) &_)Fr Keep.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
apply(segQ_five Q s t ev tab T).
- apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Keep;rewrite Yo by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);nia.
Qed.
Lemma xinv_phraseQ {F}(Q:word 64->N->Prop)stmt(x y:state 64 F)root stack ev rec tail l fuel rr:nested_frames root stack((ev,rec)::tail) ->Yeh(effect_function YcP fuel)stmt=true ->mapped x ->xinvQ Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaZ rr ->xinvQ Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx&Sq)E Good;split;[exact(Yf9K stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YTf x ev rec tail Px)as(hp&Hp).
exact(proj2(stack_phrase_packetQ Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.
Lemma xinv_caughtQ {F}(Q:word 64->N->Prop)(z t:state 64 F)root stack ev rec tail l exn:mapped z ->nested_frames root stack((ev,rec)::tail) ->xinvQ Q ev rec tail l z ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwR,z)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Mz N(Lz&Sq)Er Handler;split;[exact(Yf9R z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
destruct(Yie z t exn(proj1 Mz)Er Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock z))in*.
pose proof Lz as(Sz&Pz&_&_).
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcS z ev rec Sz)as Rlow.
destruct(YTf z ev rec tail Pz)as(hpz&Hpz).
destruct(exception_keeps_packetQ Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_&Su).
exact(segQ_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.
Theorem xinv_immediate_suffixQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinvQ Q ev rec tail l s ->evaluate(YRP,s)=(r,t) ->Yah r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live&Sq)Run Good.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(Ls&Ps&Pl&L88).
pose proof(YcS s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5L,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAz s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdB1 s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdV x u(w2n hp)(w2n nbytes) /\evaluate(YSV,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdB0 x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdB2 x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yy)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:YaC u ev rec).
{ apply(YdzQ s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act&Tl&_).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->YeO s p b len ->forall a,YC b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YC5 s p q)by(destruct In as[E|In];[injection E as<- <-;exact(Yfi s ev rec Act)|exact(Yfi s p q(Tl p q In))]).
destruct(YIc s p q b len a Pp Rs Cw)as(h&H&Lo2&_).
rewrite Hp in H;injection H as<-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(Yf8l s u root stack ev rec tail hp N Ps Hp(YBf s u M Mu)).
+intros low L;unfold YaK in*;rewrite Gl;exact L.
+intros a A;apply KeepU;right;lia.
+exact Seg.
- intros b0 c Bb Cc;unfold Yl in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yl;rewrite Fk by lia;exact L88. }
assert(Flow:YaZ r)by(destruct r;exact Good||exact Logic.I).
assert(Squ:segQ Q u ev)by exact(segQ_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseQ Q YSV u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvQ_data Q z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply YBf;[exact(YI _ _ _ _ Tail Mu)|exact(YI _ _ _ _ Run M)].
Qed.
Lemma xinv_immediate_bodyQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinvQ Q ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YbVh s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRP,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(xinv_phraseQ Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(xinv_phraseQ Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yig s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixQ Q u t root stack ev rec tail l hp nbytes r(YI _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem xinv_immediate_dispatchQ {F}(Q:word 64->N->Prop)b(s t:state 64 F)root stack ev rec tail l hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(Ybto b Range)as L.
unfold routed_leaf in L;destruct(Yge _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YlE _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Ybtr b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YbuA b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(xinv_immediate_bodyQ Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvQ_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply YBf;[exact(YI _ _ _ _ Body M)|exact(YI _ _ _ _ Run M)].
Qed.
Theorem xinv_push_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp b:95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchQ Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Theorem xinv_static_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l op fuel:Yxy YcP fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvQ Q ev rec tail l z).
{ intros z r Run Flow;unfold Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(YlE _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(xinv_phraseQ Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Import QbAh QLZ.
Theorem swap_dispatch_packetQ {F}(Q:word 64->N->Prop)b(s t:state 64 F)root stack ev rec tail l r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvQ Q ev rec tail l x).
change(P t).
refine(Yf94 ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvQ_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx&_) &_);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx&Px&Plx&Lx) &Sq)E.
destruct(YTf x ev rec tail Px)as(hp&Hp).
destruct(Ye0c x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye0Y x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold YmA;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,Yl x ev 8=panSem.Word b1 ->Yl x ev 232=panSem.Word c1 -> (forall l',Yl x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py&Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+unfold Yl in*;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.
Theorem swap_byte_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l b:144<=b<=159 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=YaY s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvQ Q ev rec tail l z)by(intros z r Run Good;exact(swap_dispatch_packetQ Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Lemma xinv_positionsQ {F}(Q:word 64->N->Prop)(x y:state 64 F)root stack ev rec tail l i j sp rv:nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->Yl x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvQ Q ev rec tail l x ->evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvQ Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0&Sq)E;split;[exact(Yf9L x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx&Px&Plx&Lx).
destruct(YTf x ev rec tail Px)as(hp&Hp).
assert(Bk:forall b1 c1,Yl x ev 8=panSem.Word b1 ->Yl x ev 232=panSem.Word c1 -> (forall l',Yl x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.
Lemma xinv_positionedQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvQ Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->xinvQ Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(xinvQ_data Q u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsQ Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBb(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem extended_swap_packetQ {F}(Q:word 64->N->Prop)exchange(s t:state 64 F)root stack ev rec tail l:eval s Yaq=Some(ValWord(n2w(YMz exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
set(en:=YaY s(n2w(YMz exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;destruct(Ye1r exchange)as(Route&Look).
apply(Yf9J en z _ _ _(xinvQ Q ev rec tail l)r Route Look eq_refl M(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:xinvQ Q ev rec tail l entry)by exact Live.
destruct exchange; [refine(Yf9I ev rec(xinvQ Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|refine(Yf9H ev rec(xinvQ Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinvQ Q ev rec tail l x)=>proj1(proj1(proj1 w))) |exact(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A) |exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedQ Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl) |exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw) |idtac].
}
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t(n2w(YMz exchange))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
  Theorem xinv_extended_bank_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp b:Yq0 b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinvQ Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(extended_swap_packetQ Q false s t root stack ev rec tail l Fetch M N Live Call).
+exact(extended_swap_packetQ Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetQ Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
exact(xinv_push_byteQ Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
*exact(xinv_static_byteQ Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End QbD5.
Module QCR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qaa QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao Qaa FrameIterationWork.
Import Parameters.
Import Qcn Qad Qae QaQ Qb5 QeC QxP Qbs QsB QaF.
  Lemma YfKp {F}(a out:state 64 F)ev rec(op:word 8)bs tx msg fence first owns:Yfd a op ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 a ev rec ->evaluate(Yz,a)=(None,out) ->Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns/\ (forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals a)k).
Proof.
intros Test Fetch Ma Fr Low Gap St Body Rt.
pose proof Rt as(h&old&fresh&warm&H&Ah&Hi&_).
destruct(YGV a out ev rec h op Test Fetch Ma Fr Low Gap St H Hi Body)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(Kh:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr"))by(apply K;vm_compute;tauto).
split;[|exact K].
apply(YGl a out bs tx msg fence first h h owns Rt H); [unfold Yn in*;rewrite Kh;exact H|exact Ah|lia|apply K;vm_compute;tauto|apply K;vm_compute;tauto|exact Dom|exact Be|exact W].
Qed.
  Import Ql9 Qwg QbD5 QU2 QdU Qub Qgz QfC Qsf Qbz QAt QCs Qe0 Qma.
Lemma YfKq(op:word 8):Yq0(w2n op)=true ->Yeqw op.
Proof.
intros C;unfold Yeqw;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;right;right;right;right;right; [exists false|exists true];exact A.
- unfold YdC0 in Old;apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up;right;right;left;lia.
+unfold YdBG in Placed;apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B;right;left;lia.
*left;exact Static.
Qed.
  Theorem YfKr {F}(a out:state 64 F)root stack ev rec tail l hp(op:word 8)bs tx msg fence first:Yq0(w2n op)=true ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Check Fetch M N Hp Hi Live Call(owns&Rt&Res).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&_&_).
pose proof(YcS a ev rec Sx)as Low.
destruct(YfKp a out ev rec op bs tx msg fence first owns(or_introl(YfKq op Check))Fetch M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' &_).
assert(Fetch':eval a Yaq=Some(ValWord(n2w(w2n op))))by exact Fetch.
destruct(xinv_extended_bank_byteQ(YeO a ev)a out root stack ev rec tail l hp(w2n op)Check Fetch' M N Hp Hi(conj Live(fun b len R=>R))Call)as(_&SqOut).
destruct(Ye1v a out ev rec hp(w2n op)Check Fetch' M Fe Low Gap Hp Hi Sx Call)as(_&Obs).
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r;exact(Res ev rec(or_introl eq_refl)b len(SqOut b len Seg)).
- destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
pose proof Ps as(_&Tl&_).
pose proof(Yfi a p r(Tl p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
{ intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite Yo in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Res p r(or_intror I)b len);apply(YCc a out p tab' b len Q136);[|intros i Ii|exact Seg].
+apply KH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply KH;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End QCR.
Module Qfs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae.
Import Qam QZ Qaa Qff QfX QbD QaU Qac QeU Qf6 QaF Qaz Qap Qbn Qaj Qa6 QdM Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QadN QadP Qdu QadQ Q26 Qbc QaI QdZ Qcn QtN Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QfN QPj Qgz QjT Qe0 Qbq QaR Qa4.
Import SourceSemantics.
Import QRI Qxf QadQ Qcn QtN QDC Qa3 Qub Qwi QAt QYz QfC QUg Qbz QOz QbCv QVj Qkj.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
  Definition cellP {F}(x:state 64 F)(ev rec a:word 64)v:=Y3C x ev rec/\YuS x ev a/\memory x a=v.
Lemma cellP_data {F}(x y:state 64 F)ev rec a v:Yx y=Yx x ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Eq((Stack&Bank&Record) &Bx&Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YiI x y ev rec Eq Stack)|split;[exact(YdfK x y ev rec Eq Bank)|exact(ProofBatch0067.QDC.Ydyu x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yl in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem].
Qed.
Theorem Y4j {F}stmt(s t:state 64 F)ev rec fuel r a v:Yeh(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->YaZ r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Cls Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
exact(Yvj stmt s P Transfer _(Yp0 stmt s P Transfer YcP(YDD stmt s ev rec a v M Fr Gap Cls)M fuel)M stmt Check s r t(reached_root _ _)Live Run Flow).
Qed.
Import QaI.
  Lemma YfKs {F}(s t:state 64 F)a e addr r:eval s a=Some(ValWord addr) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Store a e,s)=(r,t) ->forall x,x<>addr ->memory t x=memory s x.
Proof.
intros A Width E x N.
destruct(eval s e)as[v|]eqn:V.
- destruct(Width v eq_refl)as(w& ->).
destruct r as[r|];[|exact(proj2(proj2(YbQ s t a e addr w A V E))x N)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
lazymatch type of E with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)in E end;first[discriminate E|injection E as _<-;reflexivity].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity.
Qed.
  Theorem YfKt {F} conditional(s t:state 64 F)ev rec a v r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->a<>(ev+n2w 0)%w ->cellP s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->YaZ r ->cellP t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:Yej(jump_body conditional)s P(jump_body conditional)).
{ refine(YdC5(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W&Ba&Old);pose proof W as((Ev&_) &_).
assert(A:eval x(YfH(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(YdJ x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)by exact(YdC3 jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YNp _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v0 Read;destruct(Width v0 Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
pose proof(YfJl x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy&_).
assert(Fields:forall i,8<=i<=232 ->Yl y ev i=Yl x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|split].
*intros base cap Bb Cc;rewrite Fields in Bb,Cc by lia;exact(Ba base cap Bb Cc).
*rewrite(YfKs x y _ _ _ res A Width E a Out);exact Old.
+intros x res y At L E Good;exact(Y4j q x y ev rec 2 res a v Old(path_mapped _ _ _ _ M At)Fr Gap Cls L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(cellP_data x z ev rec a v Eq L).
+exact(Yp0(jump_body conditional)s P T YcP(YDD(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.
Import QfN QdZ QbW.
  Theorem YfKu {F} conditional(s t:state 64 F)ev rec a:eval s Yaq=Some(ValWord(n2w(YGL conditional))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->a<>(ev+n2w 0)%w ->Ye9 ev rec a ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=YaY s(n2w(YGL conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;destruct(Ye1k conditional)as(Route&Look).
apply(YzY en z _ _ _(fun x=>cellP x ev rec a(memory s a))r Route Look eq_refl M(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(YfKt conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t(n2w(YGL conditional))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
Import QCR Qb5 QeC QaQ QdU QYz QfC QAt Qsf Qbz Qe0.
  Theorem YfKv {F} conditional(a out:state 64 F)root stack ev rec tail l bs tx msg fence first:eval a Yaq=Some(ValWord(n2w(YGL conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Call(owns&Rt&Res).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
set(op:=(n2w(YGL conditional)):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:Yfd a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(YfKp a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' &_).
pose proof(YfJo conditional a out ev rec Fetch M Fe Gap Sx Call)as(_&Obs).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab&keys&nodes&ord&tcap&size&stride&T136&_&(O1&O2&O3&O4&O5) &_&Rord&G&_).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h0&c0&fp&top&B&Hh&C&Size&Limit&Floor&Fit&_).
  assert(Cell:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->YmS ev rec x/\x<>(ev+n2w 0)%w/\Ye9 ev rec x/\YuS a ev x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x/\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i&I& ->)];[left;apply Off;lia|right;rewrite Yo by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
split;[split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition]|split;[apply Ne;cbn;tauto|split]].
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as<-;rewrite C in Cb;injection Cb as<-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X;destruct(Cell x X)as(K&O&Hd&Ba).
exact(YfKu conditional a out ev rec x Fetch M Fe Gap K O Hd(conj(Sx)(conj Ba eq_refl))Call). }
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(YCc a out ev tab b len T136);[|intros i Ii|exact Seg].
+apply KeepA;left;reflexivity.
+apply KeepA;right;exists i;auto.
- destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
pose proof Ps as(_&Tl2&_).
pose proof(Yfi a p r(Tl2 p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(YCc a out p tab' b len Q136);[|intros i Ii|exact Seg].
+apply KH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply KH;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
  Theorem YfKw {F}(a out:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a -> (forall owns,Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns) ->Yei a out ev rec -> (forall x,scratchStart<=w2n x ->YmS ev rec x ->x<>(ev+n2w 0)%w ->Ye9 ev rec x ->YuS a ev x ->memory out x=memory a x) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns&Rt&Res).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab&keys&nodes&ord&tcap&size&stride&T136&_&(O1&O2&O3&O4&O5) &_&Rord&G&_).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h0&c0&fp&top&B&Hh&C&Size&Limit&Floor&Fit&_).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x/\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i&I& ->)];[left;apply Off;lia|right;rewrite Yo by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as<-;rewrite C in Cb;injection Cb as<-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(YCc a out ev tab b len T136);[|intros i Ii|exact Seg].
+apply KeepA;left;reflexivity.
+apply KeepA;right;exists i;auto.
- destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
pose proof Ps as(_&Tl2&_).
pose proof(Yfi a p r(Tl2 p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(YCc a out p tab' b len Q136);[|intros i Ii|exact Seg].
+apply KH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply KH;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
  Definition placeP {F}(x:state 64 F)(ev rec l:word 64):=Y3C x ev rec/\YDQ x ev rec l/\Yl x ev 88=panSem.Word l.
Lemma placeP_data {F}(x y:state 64 F)ev rec l:Yx y=Yx x ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Eq((Stack&Bank&Record) &Pl&L88);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YiI x y ev rec Eq Stack)|split;[exact(YdfK x y ev rec Eq Bank)|exact(ProofBatch0067.QDC.Ydyu x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yl in Bb,Cc;rewrite Mem in Bb,Cc;exact(Pl base cap Bb Cc)|unfold Yl in*;now rewrite Mem].
Qed.
Theorem YfKx {F} conditional(s t:state 64 F)ev rec l r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(jump_body conditional,s)=(r,t) ->YaZ r ->placeP t ev rec l.
Proof.
intros M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Ne0:forall i,0<i<=232 ->(ev+n2w i)%w<>(ev+n2w 0)%w)by(intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia).
assert(Pres:Yej(jump_body conditional)s P(jump_body conditional)).
{ refine(YdC5(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W&Pl&L88);pose proof W as((Ev&_) &_).
assert(A:eval x(YfH(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(YdJ x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)by exact(YdC3 jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
pose proof(YfJl x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy&_).
assert(Fk:forall i,0<i<=232 ->Yl y ev i=Yl x ev i)by(intros i I;unfold Yl;exact(YfKs x y _ _ _ res A Width E _(Ne0 i I))).
split;[exact Wy|split].
*intros base cap Bb Cc;rewrite Fk in Bb,Cc by lia;exact(Pl base cap Bb Cc).
*rewrite Fk by lia;exact L88.
+intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof L as(W&Pl&L88).
split;[exact(Y1t q x y ev rec 2 res Old Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Good)|].
exact(Yf90 q x y ev rec l 2 res Old Mx Fr Gap W Pl L88 E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb3 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(placeP_data x z ev rec l Eq L).
+exact(Yp0(jump_body conditional)s P T YcP(Y6k(jump_body conditional)s ev rec l M Fr Gap)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.
Theorem YfKy {F} conditional(s t:state 64 F)ev rec l:eval s Yaq=Some(ValWord(n2w(YGL conditional))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YGL conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->placeP z ev rec l).
{ intros z r Run Good;destruct(Ye1k conditional)as(Route&Look).
apply(YzY en z _ _ _(fun x=>placeP x ev rec l)r Route Look eq_refl M(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros u o Body Flow;apply(YfKx conditional(set_locals FEMPTY(dec_clock en))u ev rec l o M Fr Gap Live Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t(n2w(YGL conditional))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import QOz Qsf.
  Theorem YfKz {F} conditional(a out:state 64 F)root stack ev rec tail l:eval a Yaq=Some(ValWord(n2w(YGL conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
destruct(YfKy conditional a out ev rec l Fetch M Fe Gap(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&_&R0&_).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp&Hp&Hi).
set(op:=(n2w(YGL conditional)):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:Yfd a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(YGV a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
pose proof(YfJo conditional a out ev rec Fetch M Fe Gap Sx Call)as(_&Obs).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
  assert(Kc:forall x,(w2n x+8<=scratchStart \/(w2n rec+104<=w2n x/\w2n x<w2n ev) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->YuS a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|[X|X]]]; [rewrite Off in X by(cbn in I;intuition lia);lia|rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
apply(YfKu conditional a out ev rec x Fetch M Fe Gap).
- split;[destruct X as[X|[X|[X|X]]];[left;exact X|right;exact(proj1 X)|right;subst x;rewrite Off by lia;lia|right;subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|exact Nr].
- exact(conj Sx(conj Bx eq_refl)).
- exact Call. }
apply(YUv a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
pose proof(YTM a ev rec base(w2n cap)hp(Yfi a ev rec Act)Fe Hp Lw Fit ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
apply Kc;[|exact(Ba x Bm)].
destruct(Yf8y a ev rec hp x(Yfi a ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];auto.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(YIc a p q b len x(Yfi a p q(Tl p q In))Rs Cw)as(h&H&Lo2&_).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;exact(Wlow x Lo2).
Qed.
End Qfs.
Module QbD6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLT Qaf QaM Qag Qck QN QT QJ Qgn Qao.
Open Scope N_scope.
Import QaMg Qa3 Q7o QEC Qav Qaq Qcs ProtectedGlobal.
Import asm.
Import panLang.
Import Q2l Qaq Qam Q7o QDL QiH Qaea Qi7.
Import Parameters.
Theorem YfL0 {F}(s:state 64 F) (ev sp addr:word 64):code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n sp<=w2n ev ->w2n ev+280<=scratchEnd ->w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w -> (forall p u args,reached Ydc s p u ->YN p(strlit "memzero")args ->forall d n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n sp) ->Yft Ydc s addr.
Proof.
intros C Ev Ord Roof Above A32 A40 Bounds.
destruct expand_syntax as(Check&Scalar&Globals);destruct expand_helpers_closed as(Closed&Pure).
apply(YbRl YdFR(fun _ _=>false)(fun f=>YdFV f||bool_decide(f=strlit "memzero"))_ _ _ Check).
- intros p u f args b ls rt At Site Allow En;pose proof(YJ _ _ C _ _ At)as Cu.
apply orb_true_iff in Allow as[Reader|Zero].
+pose proof(YeP Y3c YdFV Pure u f args b ls rt Cu En Reader)as Safe.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaU Y3c YdFV Pure _(set_locals ls(dec_clock u))_ st Cu Safe Reach)as Bad;discriminate Bad.
+apply bool_decide_spec in Zero;subst f;apply(YdKX u(strlit "memzero")args b ls rt addr Cu eq_refl En).
intros d n Eval;specialize(Bounds p u args At Site d n Eval);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
- intros a e u dst v At Ok D V;destruct(YdFW a e Ok)as(i&I& ->).
pose proof(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _ C Globals At))as G.
rewrite(YdJ u _ ev i(eq_trans G Ev))in D;injection D as<-.
destruct(YMd expand_mark YdFT Closed Ydc FEMPTY Scalar s u _ e C ltac:(intros k sh Bad;discriminate Bad)At Ok v V)as(w& ->).
split;[destruct I as[->| ->];assumption|exact Logic.I].
- intros a e st dst At Bad;discriminate Bad.
Qed.
End QbD6.
Module QbD7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLT QaM QN QT QJ QbA Qgn Qao QZ.
Open Scope N_scope.
Import QU QaMg Qa3 ProtectedGlobal QbA.
Import asm.
Import panLang.
Import QDL QiH Qi7.
Import Parameters.
Import QbD6 Qa3.
Theorem YfL1 {F}(s t:state 64 F)ev mem len cap amount fp sp r:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "expand_by")amount ->Yl s ev 24=Word mem ->Yl s ev 32=Word len ->Yl s ev 40=Word cap ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->w2n ev+280<=scratchEnd ->w2n amount<274877906944 ->evaluate(Ydc,s)=(r,t) ->forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory t addr=memory s addr.
Proof.
intros C Ev X Mem Len Cap Fp Sp Fit Order Count Before Roof Small Run a High A32 A40.
refine(YhE Ydc s a C _(_,s)(reached_root _ _)eq_refl r t Run).
apply(YfL0 s ev sp a C Ev Before Roof High A32 A40).
change scratchEnd with 2965299200 in Roof.
assert(Shape:Ydc=YdH2)by reflexivity.
rewrite Shape;exact(YdHG s ev mem len cap amount fp sp C Ev X Mem Len Cap Fp Sp Fit Order Count Before ltac:(lia)ltac:(lia)ltac:(lia)).
Qed.
End QbD7.
Module QbD8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL QaZ Qa1T.
Import backend_common.
Import Qax Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import QvJ Qaj QZ QaG Qao QaeN Qq6.
Local Opaque YT6.
Import QaeD Qbc Qwu Qi7 QvK QjF QvJ QdF Qow QiH Qaa.
Local Opaque Yi evaluate.
Import QbD7 QXE Qa3 Qf3 QarU QbE QdS Qae5 QQP Q8Y Qar.
Theorem YfL2 {F}(s t:state 64 F)rv ev(mem len cap fp sp base:word 64)a b c d h i j k:mapped s ->YH ev ->YF s ev ->FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->Yl s ev 24=Word mem ->Yl s ev 32=Word len ->Yl s ev 40=Word cap ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n base<=spendable s ev/\ (YZ s ->Yae s ev ->Yae t ev) /\ (YZ s ->YZ t) /\ (forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ (forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Run.
destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YdHt s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
  destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
  lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yrk _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord YjW))as[->|NE];[eexists;reflexivity|].
destruct(Y8w aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(YdD _(Yb3 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn;reflexivity).
pose proof(YfJt gen z2 ev tot v2(YI _ aen z _ Add Mm)Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord YjW))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in*;change(w2n YjW)with 18446744073709551615;lia.
- destruct(Y8w aen z base f(ValWord tot)Ha Hb Add NE)as(sum&Eq&Ext);injection Eq as<-;lia. }
destruct(YI6 gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
  destruct(Yrk _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(Ydc,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite<-Mgen;reflexivity| |];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YI _ gen z2 _ Cr2(YI _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YF een ev)by(unfold YF;now rewrite Ge).
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(YfL1 een z3 ev mem len cap dl fp sp(Some(panSem.Return v3)) (proj1 Me)E X);try exact Cr3;try assumption;try(rewrite Ge;assumption);try(unfold Yl;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YdHq _ _ _ _ Tail4)as(Mt&Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,Qa3.Ybn,Yl;rewrite Mtl,Elast.
change(spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,Qa3.Ybn,Yl.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,Qa3.Ybn,Yl in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,Qa3.Ybn,Yl;lia.
- split.
{ intros Arena Buffer.
apply(Yee z3 t ev).
- unfold Yx;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(Ye2B een z3 ev dl v3 fp sp Me Fr E(YbJz s een(eq_sym Ge)Arena)_ _ Order Before _ X ltac:(lia)Cr3).
+now rewrite Ge.
+now rewrite Ge.
+apply(Yjs s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(YbJz z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(YbJz s een(eq_sym Ge)Arena). }
split.
+intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(YdFa een z3 key v3 Key(proj1 Me)Cr3);now rewrite Ge.
+intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
Qed.
Import QbE.
End QbD8.
Module QbD9.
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
Import QT QbD8 Qaa QZ Qao QQ Qq6 QbE Qcl Qbu Qf3 Qar Qcn QbK Qa6 QaG.
Open Scope N_scope.
Theorem YfL3 {F}(s t:state 64 F)rv ev rec base a b c d h i j k:mapped s ->YH ev ->Yae s ev ->Ya7 s ev rec ->YZ s ->FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n base<=spendable s ev/\ Yae t ev/\ Ya7 t ev rec.
Proof.
intros M Fr Buf(Ev&Cur&Empty&Stack)Arena Bs Sa Sz Run.
pose proof Buf as(fp&Fp&Floor&Count&Fit).
destruct Stack as(b0&h0&cap&fp' &top&B&H&C&HCap&Limit&Min&Max&Sp&Fp' &_&Order&Before).
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfL2 s t rv ev(Y8(memory s)ev 24) (Y8(memory s)ev 32) (Y8(memory s)ev 40)fp top base a b c d h i j k M Fr Ev Bs Sa Sz(Ybt _ _ _) (Ybt _ _ _) (Ybt _ _ _)Fp Sp Fit Order Count Before Run)as(Debit&Layouts&Arenas&Keys&Words).
destruct(Arenas Arena)as(hp&fp2&sp2& (_&Fp2&Sp2) &_&_&Floor2&Order2&_).
split;[exact Debit|split;[exact(Layouts Arena Buf)|]].
assert(Fields:forall o,List.In o[8;16;232] ->Yl t ev o=Yl s ev o).
{ intros o Ko;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct Ko as[<-|[<-|[<-|[]]]];apply Words;first[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold Ya7,YF,empty_word in*.
destruct Empty as(ew&Ew).
split;[rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;auto 9);exact Ew.
- rewrite Keys in Sp2 by(cbn;auto 9);rewrite Sp in Sp2;injection Sp2 as<-.
exists b0,h0,cap,fp2,top;rewrite !Fields by(cbn;auto);repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.
Corollary YfL4 {F}(s t:state 64 F)rv ev rec base a b c d h i j k:mapped s ->YH ev ->Yae s ev ->Ya7 s ev rec ->YZ s ->FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n base<=spendable s ev/\ Ya7 t ev rec.
Proof.
intros M Fr Buf St Arena B Sa Sz E.
destruct(YfL3 s t rv ev rec base a b c d h i j k M Fr Buf St Arena B Sa Sz E)as(Debit&_&Stack);auto.
Qed.
End QbD9.
Module QbDA.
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
Import QT QbD8 Qaa QZ Qao QQ Qq6 QbE Qcl Qbu Qf3 Qar Qa6 QaG.
Open Scope N_scope.
Import QbD9 Ql9 Qgz Qub Qvi Qd5.
Theorem YfL5 {F}(origin s t:state 64 F)rv ev rec base a b c d h i j k:mapped s ->YH ev ->Yae s ev ->w2n rec+104<=w2n ev ->YdO origin s ev rec ->YZ s ->FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n base<=spendable s ev/\ YdO origin t ev rec.
Proof.
intros M Fr Buffer Gap((Stack&Bank&Rc) &Old)Arena Bs Sa Sz Run.
destruct(YfL4 s t rv ev rec base a b c d h i j k M Fr Buffer Stack Arena Bs Sa Sz Run)as(Debit&St).
split;[exact Debit|].
destruct Stack as(V&Cur&Empty& (b0&h0&cap&fp&top&_&_&_&_&_&_&_&Sp&Fp&_&Order&Before)).
destruct Buffer as(fp' &Fp' &Floor&Count&Fit);rewrite Fp in Fp';injection Fp' as<-.
destruct(YfL2 s t rv ev(Y8(memory s)ev 24)(Y8(memory s)ev 32)(Y8(memory s)ev 40)fp top base a b c d h i j k M Fr V Bs Sa Sz(Ybt _ _ _)(Ybt _ _ _)(Ybt _ _ _)Fp Sp Fit Order Count Before Run)as(_&_&_&Keys&Words).
destruct Bank as(base' &capacity&tp&B&C&T&BT&Apart);rewrite Sp in T;injection T as<-.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Watch:forall addr,Ydz5 ev rec addr ->memory t addr=memory s addr).
{ intros addr Ob;pose proof(Ydz6 ev rec addr Gap Ob)as Away;apply Words;try(apply YUS;[exact Away|exact Room|lia]).
destruct Ob as[(o&Small& ->)|Far];[rewrite Yo by lia|];lia. }
assert(Record:forall o,o<64 ->Yl t rec o=Yl s rec o).
{ intros o H;apply Watch;left;exists o;auto. }
assert(Operands:forall o,o=8 \/o=232 ->Yl t ev o=Yl s ev o).
{ intros o[->| ->];apply Words;first[rewrite Yo by lia;lia|intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by lia;lia]. }
destruct Rc as(ev' &rec' &V' &Cur' &_&Low&_&Tag);unfold YF in V,V';rewrite V in V';injection V' as<-;rewrite Cur in Cur';injection Cur' as<-.
split;[split;[exact St|split]|].
- exists base',capacity,top;rewrite !Operands by auto;rewrite Keys by(cbn;auto 9);auto.
- exists ev,rec;unfold YF;rewrite !Keys by(cbn;auto 9).
split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite Record by lia|right].
change(Y0E(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !Record by lia.
- intros addr Ob;rewrite Watch by exact(proj1 Ob);exact(Old addr Ob).
Qed.
End QbDA.
Module QbDB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN QJ Qo3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QuM QlW Qab Qa9M Q2k Qbc.
Lemma YfL6 {F} key sh f es q fuel:arithmetic_reader fuel f=true -> @YbOZ F q ->@YbOZ F(DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as -> <-.
pose proof(Safe(set_var key v(set_locals(locals s)z))u x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Q)as End.
exact(eq_trans End(Yb3 fuel f Pure _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)).
- injection E as -> -> <-;exact(Yb3 fuel f Pure _ _ _ _ L(set_locals ls(dec_clock s))z _ C B).
Qed.
Lemma YfL7 {F} es q:@YEo F q -> @YbOZ F(Seq(Call(Some(None,None))(strlit "charge_gas")es)q).
Proof.
intros Safe s t err C E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Call _ _ _,s))as[[r|]z]eqn:Call.
- injection E as -> <-.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;destruct(extra.OPT_MMAP _ _)as[vs|]in Call;[|discriminate Call].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L in Call;[|discriminate Call].
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(evaluate(_,set_locals ls(dec_clock s)))as[[o|]u]eqn:Body in Call;[destruct o|];try discriminate Call.
+destruct(negb _)in Call;discriminate Call.
+injection Call as -> -> <-;exact(YbNh(set_locals ls(dec_clock s))u _ err C Body).
- exfalso;exact(Safe z t err(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)E).
Qed.
Theorem YfL8 {F}:@YbOZ F(Yh guestFn_charge_with_memory).
Proof.
apply(YfL6 _ _ _ _ _ 12);[vm_compute;reflexivity|].
apply(YfL6 _ _ _ _ _ 1);[vm_compute;reflexivity|].
apply YfL7, (YBb _(@Yn2 F 6));vm_compute;reflexivity.
Qed.
End QbDB.
Module QbDC.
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
Import QN QT Qao QQ Qq6 QbE Qar Qa6.
Open Scope N_scope.
Import QbD9 Ql9 Qgz Qub.
Import QbDA QbDB Qh0 Qft QJ QaU.
Lemma YfL9 {F}(s:state 64 F)args p ls rt:mapped s ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->p=Yh guestFn_charge_with_memory/\ exists base a b c d h i j k:word 64,FLOOKUP ls(strlit "base")=Some(ValWord base) /\ FLOOKUP ls(strlit "start")=Some(Yjv a b c d) /\ FLOOKUP ls(strlit "size")=Some(Yjv h i j k).
Proof.
intros M(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",Yht);(strlit "size",Yht)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Ok in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
match goal with H:snd(_,One)=shape_of ?v|- _=>destruct v as[[base]| |];try discriminate H end.
repeat match goal with H:snd(_,Yht)=shape_of ?v|- _=>let a:=fresh "a" in let b:=fresh "b" in let c:=fresh "c" in let d:=fresh "d" in destruct(YFP v(eq_sym H))as(a&b&c&d& ->);clear H end.
split;[reflexivity|];do 9 eexists;repeat split;reflexivity.
Qed.
Lemma YfLA {F}(origin s t:state 64 F)ev rec args p ls rt r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdO origin s ev rec ->Yae s ev ->YZ s ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YdO origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena Enter Run Flow.
destruct(YfL9 s args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(proj2(YfL5 origin entry t rv ev rec base a b c d h i j k M Fr Buf Gap Bank Arena Base Start Size Run)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Ysj origin s t ev rec(YfL8 entry t ex(proj1 M)Run)Bank).
Qed.
Import Qsa.
Lemma YfLB {F}(s t:state 64 F)ev rec args p ls rt r:mapped s ->YH ev ->Yjo s ev rec ->YZ s ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yah r ->Yjo t ev rec.
Proof.
intros M Fr(St&Buf)Arena Enter Run Flow.
destruct(YfL9 s args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
set(en:=set_locals ls(dec_clock s))in Run.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- destruct(YfL3 en t rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_&Layout&Stack);split;assumption.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Ytt s t ev rec(YfL8 en t ex(proj1 M)Run)(conj St Buf)).
Qed.
End QbDC.
Module QRw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qe8 QZ Qff QfX Qak Qh0 Qft QbK QaF Qmn.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn ProtectedGlobal QbK.
Import Qf3 Qa3.
Import Qao Qa6 QfD FrameIterationWork QbT Qex QdF.
Import Qax QHJ Qwz.
Import QbD9 QbE Qar Q8Y Qbu QzB Qe8.
Definition YfLC:=match Yh guestFn_op_mload with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YfLD:=match YfLC with Seq _ q=>q|_=>Skip end.
Lemma YfLE:Yeh(effect_function YAm 8)YfLD=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfLF {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Ya7 s ev rec ->Yae s ev ->YZ s ->evaluate(Yh guestFn_op_mload,s)=(Some(panSem.Return rv),t) ->spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Live Buffer Arena Run.
change(evaluate(DecCall(strlit "start")Yht(strlit "stack_pop")[]YfLC,s)=(Some(panSem.Return rv),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&mid&last&_&Look&Pop&Body& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YGv Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct Live as(V&Cur&Empty&St).
destruct(YDO en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YFR en mid ev sp val V Read Pop)as(G&_&Cells).
pose proof(Yd9C en mid ev(Some(panSem.Return val))M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
assert(Gx:globals x=globals s)by exact G.
assert(Sx:Ya7 x ev rec).
{ unfold Ya7,YF,empty_word in*;rewrite Gx;auto. }
assert(Ax:YZ x)by exact(YbJz s x(eq_sym Gx)Arena).
assert(Mx:mapped x)by exact(YI _ en _ _ Pop M).
assert(Slots:forall i,List.In i[24;32;40;64;192] ->memory x(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i In;apply Cells;intro Eq;apply YdC in Eq;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try reflexivity;discriminate. }
assert(Bx:Yae x ev).
{ unfold Yae,Y8 in*;cbn zeta in*;rewrite Gx,!Slots by(cbn;auto 8);exact Buffer. }
assert(Bal:spendable x ev=spendable s ev).
{ unfold spendable,Qa3.Ybn,Yl;rewrite !Slots by(cbn;auto 8);reflexivity. }
destruct(Yrk _ _ _ _ _ _ Body)as(args&pc&ls2&sh&v&post&Args&Lookup&Charge&End).
change(evaluate(YfLD,set_locals(locals x)post)=(Some(panSem.Return rv),last))in End.
cbn[extra.OPT_MMAP eval]in Args;change(locals x)with(locals s|+ (strlit "start",val))in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",Yht);(strlit "size",Yht)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mx),Fn in Lookup;destruct(_&&_)%bool eqn:Ok in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with H:snd(_,Yht)=shape_of val|- _=>destruct(YFP val(eq_sym H))as(a&b&c&d& ->)end.
lazymatch type of Charge with evaluate(_,?q)=_=>set(entry:=q)in Charge end.
destruct(YfL4 entry post v ev rec(n2w 3)a b c d(n2w 32)(n2w 0)(n2w 0)(n2w 0)Mx Fr Bx Sx Ax eq_refl eq_refl eq_refl Charge)as(Pay&Placed).
pose proof(YfJw YfLD(set_locals(locals x)post)last ev rec 8 _ YfLE(YI _ entry _ _ Charge Mx)Fr Placed End Logic.I)as(_&Eq).
change(spendable last ev=spendable post ev)in Eq.
change(spendable post ev+3<=spendable x ev)in Pay.
change(spendable last ev+3<=spendable s ev);lia.
Qed.
Import QuN QfD Qwz.
Theorem YfLG {F}(s t:state 64 F)(b:word 8)price ev rec:w2n b=81 ->mapped s ->YH ev ->Ya7 s ev rec ->Yae s ev ->YZ s ->Ys0 s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr St Buf Arena(pc&z&rv&Pc&Fetch&Grade&Body&End).
set(en:=YaY(Ybj(YaX s)pc)(w2w b))in Body.
assert(Route:exists cost,Yge(w2w b:word 64)dispatcher=Some(cost,Some(Ykl(strlit "op_mload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;vm_compute;eexists;reflexivity. }
destruct Route as(cost&R);destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Body.
assert(Fn:FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)))by(vm_compute;reflexivity).
destruct(YaT6 _ _ en z rv(proj1 M) (Yxw _ _ Fn)Body)as(v&last&E&Mem&G).
pose proof(YfLF(set_locals FEMPTY(dec_clock en))last ev rec v M Fr St Buf Arena E)as Debit.
change(spendable(Yj t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qa3.Ybn,Yl;rewrite Mem;exact Debit.
Qed.
End QRw.
Module QUP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qaa Qff QfX QbD QaU Qac QeU Qf6 QaF Qaz Qap Qbn Qaj Qbb Qa6 Qy9.
Import SourceSemantics.
Import FrameIterationWork.
Import Qdu Qff QfX QdZ Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QfN QPj Qgz QjT Qe0 Qbq QG QaR Qah Qa4 QRI Qwf Qxf QgH QfD QuN QC7 QbD QNz QOA QbCw Qfs Qkj.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
  Lemma YfLH input ctxt s0 k ev rec a v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->scratchStart<=w2n a ->Yej QG.entry_call start(fun x=>cellP x ev rec a v)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>cellP x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y)by(intros x y E;exact(cellP_data x y ev rec a v E)).
assert(Ord:forall p,Yeh(effect_function YcP 2)p=true ->Yej QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(Y4j p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Ba&Old).
split;[exact(proj1(Y8Z x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite(YG3 x y ev Fr K 8 ltac:(lia))in Bb;rewrite(YG3 x y ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
- rewrite K by exact Sa;exact Old. }
apply YbN9;[exact Same| |].
- apply(YDD _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbN6.
+apply Ord;vm_compute;reflexivity.
+refine(YfKb input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(Y4j YdCB u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good||contradiction)).
Qed.
Import QfN QdZ QbW QbD.
  Theorem YfLI input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64)f body a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) ->Yej QG.entry_call start(fun x=>cellP x ev rec a(memory s a))body ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ye9 ev rec a ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=YaY s op).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzY en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Import QCR Qb5 QeC QdU Qbz Qe0.
  Theorem YfLJ input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 53)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Fetch M N Live Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
destruct calldata_nullary_route as(R&Fn).
apply(YfKw a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Rt.
set(op:=(n2w 53):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:Yfd a op)by(left;right;right;right;left;reflexivity).
exact(proj1(YfKp a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)).
- exact(proj2(YfKn input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Out Hand Ba.
exact(YfLI input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfLH input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)Site Fetch M Fe Gap Hand(conj Sx(conj Ba eq_refl))Call).
Qed.
Import QG3 QgC QwD QOz.
  Lemma YzP {F}(s:state 64 F)ev rec hp a:YC5 s ev rec ->YH ev ->Yn s hp ->Yev s ev a ->w2n a+8<=w2n hp \/(w2n rec+104<=w2n a/\w2n a<w2n ev/\scratchStart<=w2n a) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(Y7J s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;exact H|].
destruct(Yf8H s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;exact H2|right;left;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yo;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
  Lemma YfLK input ctxt s0 k ev rec l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->w2n rec+104<=w2n ev ->Yej QG.entry_call start(fun x=>placeP x ev rec l)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>placeP x ev rec l).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Same:forall x y,Yx y=Yx x ->P x ->P y)by(intros x y E;exact(placeP_data x y ev rec l E)).
assert(Ord:forall p,Yeh(effect_function YcP 2)p=true ->Yej QG.entry_call start P p).
{ intros p Ch x r y At(W&Pl&L88)E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(Y1t p x y ev rec 2 r Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(Yf90 p x y ev rec l 2 r Ch Mx Fr Gap W Pl L88 E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Pl&L88).
assert(Sl:forall i,i<=232 ->Yl y ev i=Yl x ev i)by exact(YG3 x y ev Fr K).
split;[exact(proj1(Y8Z x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite Sl in Bb,Cb by lia;exact(Pl base cap Bb Cb).
- rewrite Sl by lia;exact L88. }
apply YbN9;[exact Same| |].
- apply(Y6k _ start ev rec l M Fr Gap _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbN6.
+apply Ord;vm_compute;reflexivity.
+refine(YfKb input ctxt s0 k P D Same Scr _).
intros u z r Mu(W&Pl&L88)Push Good.
assert(Ch:Yeh(effect_function YcP 2)YdCB=true)by(vm_compute;reflexivity).
assert(Fl:YaZ r)by(destruct r;exact Good||contradiction).
split;[exact(Y1t YdCB u z ev rec 2 r Ch Mu Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Push Fl)|].
exact(Yf90 YdCB u z ev rec l 2 r Ch Mu Fr Gap W Pl L88 Push Fl).
Qed.
  Theorem YfLL input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l(op:word 64)f body:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) ->Yej QG.entry_call start(fun x=>placeP x ev rec l)body ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzY en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import QAt QfC QUg.
  Theorem YfLM input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 53)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Fetch M N Live Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
destruct calldata_nullary_route as(R&Fn).
destruct(YfLL input ctxt s0 k a out ev rec l _ _ _ D R Fn(YfLK input ctxt s0 k ev rec l D Fe Gap)Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&_&R0&_).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp&Hp&Hi).
set(op:=(n2w 53):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:Yfd a op)by(left;right;right;right;left;reflexivity).
destruct(YGV a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
pose proof(proj2(YfKn input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(Kc:forall x,((w2n rec+104<=w2n x/\w2n x<w2n ev/\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->YuS a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]]; [rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:YmS ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Ye9 ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfLI input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfLH input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)Site Fetch M Fe Gap Hd(conj Sx(conj Bx eq_refl))Call). }
apply(YUv a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YzP a ev rec hp x(Yfi a ev rec Act)Fe Hp A)as[X|X];[exact(Wlow x X)|].
pose proof(YTM a ev rec base(w2n cap)hp(Yfi a ev rec Act)Fe Hp Lw Fit ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
exact(Kc x X(Ba x Bm)).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(YIc a p q b len x(Yfi a p q(Tl p q In))Rs Cw)as(h&H&Lo2&_).
unfold Yn in Hp;rewrite Hp in H;injection H as<-;exact(Wlow x Lo2).
Qed.
End QUP.
Module QbDD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qe8 Qak Qft Qbn.
Local Opaque Yi guestAst evaluate dispatcher.
Import ProtectedGlobal.
Import Qa3.
Import Qao Qa6 FrameIterationWork Qex.
Import QHJ.
Import QbE Qar Q8Y Qbu Qe8.
Import QbDC QbCt QadR QRw QbCv QNz Ql9 Qgz Qdu.
Definition YfLN:=match YfLC with Seq p _=>p|_=>Skip end.
Lemma YfLO {F}(origin x t:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YdO origin x ev rec ->Yae x ev ->YZ x ->evaluate(YfLC,x)=(r,t) ->YaZ r ->YdO origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena E Flow.
change(evaluate(Seq YfLN YfLD,x)=(r,t))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Charge:forall o z,evaluate(YfLN,x)=(o,z) ->YaZ o ->YdO origin z ev rec).
{ intros o z;apply(YfJg(fun y=>YdO origin y ev rec)(fun a b=>Ysj origin a b ev rec)).
intros b ls sh result u Enter Body Good;exact(YfLA origin x u ev rec _ b ls sh result M Fr Gap Bank Buf Arena Enter Body Good). }
destruct(evaluate(YfLN,x))as[[res|]z]eqn:C in E.
- injection E as<- <-;exact(Charge _ z C Flow).
- pose proof(Charge _ z C I)as Bz;pose proof(YI _ x z _ C M)as Mz.
refine(YfJm YfLD z origin ev rec(fun _=>false)8 Mz Fr Gap ltac:(intros q H;discriminate H)YfLD _ z r t(reached_root _ _)Bz E Flow).
apply YdCG;vm_compute;reflexivity.
Qed.
Theorem YfLP {F}(origin s t:state 64 F)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdO origin s ev rec ->Yae s ev ->YZ s ->evaluate(Yh guestFn_op_mload,s)=(r,t) ->YaZ r ->YdO origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena.
change(evaluate(DecCall(strlit "start")Yht(strlit "stack_pop")[]YfLC,s)=(r,t) ->YaZ r ->YdO origin t ev rec).
apply(YfJh(fun y=>YdO origin y ev rec)(fun a b=>Ysj origin a b ev rec)).
intros b ls rt Enter;pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YGv Look)as ->.
set(node:=DecCall(strlit "start")Yht(strlit "stack_pop")[]YfLC).
split.
- intros v u z o Pop End Flow.
assert(Bu:YdO origin u ev rec).
{ exact(YkU node s origin ev rec node(strlit "stack_pop") []M Fr Gap eq_refl(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Bank Enter Pop I). }
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
pose proof(proj1(proj1(proj1 Bank)))as V.
destruct(YDO en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YFR en u ev sp v V Read Pop)as(G&_&Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:Yae x ev).
{ unfold Yae,Y8 in*;cbn zeta in*;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply YdC in Eq;try reflexivity;discriminate);exact Buf. }
exact(YfLO origin x z ev rec o(YI _ en u _ Pop M)Fr Gap(Ysj origin u x ev rec eq_refl Bu)Bx(YbJz s x(eq_sym Gx)Arena)End Flow).
- intros ex u Pop;exact(YkU node s origin ev rec node(strlit "stack_pop") []M Fr Gap eq_refl(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Bank Enter Pop eq_refl).
Qed.
End QbDD.
Module QbDE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe7.
Import Ast.
Import QdL QaZ Qa1T.
Import backend_common.
Import Qax Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import QvJ Qaj QZ QaG Qao QaeN Qq6.
Local Opaque YT6.
Import QaeD Qbc Qwu Qi7 QvK QjF QvJ QdF Qow QiH Qaa.
Local Opaque Yi evaluate.
Import QbD7 QXE Qa3 Qf3 QarU QbE QdS Qae5 QQP Q8Y Qar QarR QarS QbCX Qab.
  Theorem YfLQ {F}(s t:state 64 F)rv ev(mem len cap fp sp base:word 64)a b c d h i j k:mapped s ->YH ev ->YF s ev ->FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->Yl s ev 24=Word mem ->Yl s ev 32=Word len ->Yl s ev 40=Word cap ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->scratchStart<=w2n mem ->YZ s ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n base<=spendable s ev/\ (YZ s ->Yae s ev ->Yae t ev) /\ (YZ s ->YZ t) /\ (forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ (forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr) /\ (forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Floor Arena0 Run.
destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YdHt s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
  destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
  lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yrk _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord YjW))as[->|NE];[eexists;reflexivity|].
destruct(Y8w aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(YdD _(Yb3 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn;reflexivity).
pose proof(YfJt gen z2 ev tot v2(YI _ aen z _ Add Mm)Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord YjW))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in*;change(w2n YjW)with 18446744073709551615;lia.
- destruct(Y8w aen z base f(ValWord tot)Ha Hb Add NE)as(sum&Eq&Ext);injection Eq as<-;lia. }
destruct(YI6 gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
  destruct(Yrk _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(Ydc,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite<-Mgen;reflexivity| |];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YI _ gen z2 _ Cr2(YI _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YF een ev)by(unfold YF;now rewrite Ge).
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(YfL1 een z3 ev mem len cap dl fp sp(Some(panSem.Return v3)) (proj1 Me)E X);try exact Cr3;try assumption;try(rewrite Ge;assumption);try(unfold Yl;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z3 addr=memory een addr).
{ pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
destruct(classic(dl=n2w 0))as[Z|NZ].
- subst dl;intros addr _;pose proof(YfIk een z3 _ X Cr3)as Zf.
change(memory(Yj z3)addr=memory(Yj een)addr);rewrite Zf;reflexivity.
- assert(Bm:Yl een ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;unfold Yl;rewrite Ne by auto;exact Mem).
assert(Ln:Yl een ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;unfold Yl;rewrite Ne by auto;exact Len).
assert(Cp:Yl een ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;unfold Yl;rewrite Ne by auto;exact Cap).
assert(Sz':Ya een(strlit "expand_by")(n2w(w2n dl)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n dl)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
assert(Ae:YZ een)by exact(YbJz s een(eq_sym Ge)Arena0).
assert(Fe:FLOOKUP(globals een)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Se:FLOOKUP(globals een)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Ge;exact Sp).
destruct(N.le_gt_cases(w2n len+w2n dl)(w2n cap))as[Within|Grow].
+assert(Lim:w2n mem+w2n cap<=w2n ev)by lia.
exact(proj1(Ye22 een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)v3 Me Fr E Bm Ln Cp Sz' NZ' Floor Within Lim Cr3)).
+assert(Safe:w2n len+w2n dl+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(proj1(Ye25 een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)fp sp v3 Me Fr E Ae Bm Ln Cp Sz' NZ' Fe Se Order Before Floor Fit Grow Safe Cr3)). }
destruct(YdHq _ _ _ _ Tail4)as(Mt&Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,Qa3.Ybn,Yl;rewrite Mtl,Elast.
change(spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,Qa3.Ybn,Yl.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,Qa3.Ybn,Yl in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,Qa3.Ybn,Yl;lia.
- split.
{ intros Arena Buffer.
apply(Yee z3 t ev).
- unfold Yx;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(Ye2B een z3 ev dl v3 fp sp Me Fr E(YbJz s een(eq_sym Ge)Arena)_ _ Order Before _ X ltac:(lia)Cr3).
+now rewrite Ge.
+now rewrite Ge.
+apply(Yjs s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(YbJz z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(YbJz s een(eq_sym Ge)Arena). }
split.
+intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(YdFa een z3 key v3 Key(proj1 Me)Cr3);now rewrite Ge.
+split.
*intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
*intros addr Small;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Low by exact Small.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
change(memory z2 addr=memory s addr);rewrite Mz2;[now rewrite Mgen| |];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbDE.
Module Q8d.
Import Base.
Import panSem.
Import Qae QST QaQ.
Theorem Yrm {F}(s:state 64 F)bs tx msg fence first left right:Y7 s bs tx msg fence first left ->Y7 s bs tx msg fence first right ->Y7 s bs tx msg fence first(fun b len=>left b len \/right b len).
Proof.
intros(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W&Group&Unique&Bounds) (h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yn in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Ywq s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Ywq s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Ywq s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len[I|I];[apply Bounds|apply Bounds'];assumption]].
split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len d size[L|R0]Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)b len d size R0 Seg)].
Qed.
End Q8d.
Module QbDF.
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
Import SourceSemantics.
Import QJ Qaf QY QG QT QN Qah QQ Qag QaW Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QlC Qbg QcH QJ Qfi Qayy QYJ Qby Qa7 QaxM QrD Qaw QgV QaP.
Definition Y9g:=match Yh guestFn_op_tload with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition YfLR(p:prog 64):=match p with|Dec k One(Var Global key) (Seq(panLang.Call _ f[Var Local va;Var Local dest])_)=>bool_decide(k=strlit "key") &&bool_decide(key=strlit "evm_key_buf") &&bool_decide(f=strlit "u256_to_be32") &&bool_decide(dest=strlit "key") |_=>false end.
Definition YfLS f:=YeWQ f&&negb(existsb(fun k=>bool_decide(f=k))(map strlit["op_dispatch";"op_sload";"op_sstore";"op_tload";"op_tstore"])).
Example word_key_after_init:forallb(cut_entry Yea YfLR YfLS)(functions guestAst)=true/\ Yfu Yea YfLR YfLS QG.entry_call=true/\ Yfu Yea YfLR YfLS Y9g=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfLT input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Y9g s ->exists kb sk,FLOOKUP(globals s)Yeu=Some(ValWord kb) /\w2n kb+32<=scratchStart/\ w2n sk+52<=scratchStart/\forall p x,reached Y9g s p x ->FLOOKUP(globals x)sk_key=Some(ValWord sk).
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct word_key_after_init as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Reach)as Cs.
destruct(YeWU input ctxt s0 k st D Reach)as(bs&kb&Al&B&Key&Space).
destruct(YcTf input ctxt s0 k st D Reach)as(hp&Heap&Hi&base&tab&B0&_&_&Gap&Fit&_).
rewrite B in B0;injection B0 as<-.
destruct(YcTO start st M(Yac _ _ _ D)Reach)as(sk&Sk&hp2&H2&SkEnd&Hi2).
change(w2n Yy)with scratchStart in Hi,Hi2.
exists kb,sk;split;[rewrite(proj2(Yai _ _(proj1(proj2(proj2 evm_startup_checks)))YeH st _ s Cs eq_refl From));exact Key|].
split;[lia|split;[lia|]];intros p x At;destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yai _ _ Keeps _ st _ x Cs Stable(reached_trans _ _ _ _ _ _ From At)));exact Sk.
Qed.
End QbDF.
Module QbDG.
Import Base Classical.
Import list.
Import alist.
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
Import SourceSemantics.
Import QJ Qaf QG QT QN QQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qaq QJ Qq0 QaU QgV QaP.
Import Qak QU Qo7 SiteTracker QHP QbDF Qec ProtectedGlobal Qaj QfX QrD Qq1.
Definition YfLU {F}(x z:state 64 F):=globals z=globals x/\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Lemma YfLV {F} root(start:state 64 F)sk x p ls rt args o z:mapped start ->w2n sk+52<=scratchStart ->(forall q u,reached root start q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord sk)) ->forall site,reached root start site x ->QJ.entry_call x(strlit "get_transient_storage")args p ls rt ->YN site(strlit "get_transient_storage")args ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yah o ->YfLU x z.
Proof.
intros M Fit Key site Visit En Here Run Good;set(en:=set_locals ls(dec_clock x))in*.
pose proof(YJ _ _(proj1 M)_ _ Visit)as C.
assert(D:FLOOKUP Yi(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(At:reached root start(Yh guestFn_get_transient_storage)en).
{ eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En]. }
set(P:=YfLU x).
assert(T:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v E _ _(G&W);split;[rewrite(f_equal snd E:globals v=globals u);exact G|intros a A;rewrite(f_equal fst E:memory v=memory u);auto]. }
set(skcall:=fun f=>bool_decide(f=strlit "sk_make")).
assert(Ch:Yeh skcall(Yh guestFn_get_transient_storage)=true)by(vm_compute;reflexivity).
refine(Yvj root start P T _ _ M _ Ch en o z At(conj eq_refl(fun _ _=>eq_refl))Run _).
- intros q f argv Selected Calls s b l sh r t Reach(G&W)Entry Body Flow;unfold skcall in Selected;apply bool_decide_spec in Selected;subst f.
pose proof(YJ _ _(proj1 M)_ _ Reach)as Cs.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Entry as(vv&_&Ll&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn Ll)as ->.
set(entry:=set_locals l(dec_clock s))in Body;destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
+destruct(YjT entry t sk ret Cs(Key q s Reach)ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Body)as(Gl&Bytes).
split;[exact(eq_trans Gl G)|intros a A;rewrite Bytes by(right;lia);exact(W a A)].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yk6 _(YkF 6) (Yh guestFn_sk_make)ltac:(vm_compute;reflexivity)entry t _ Cs Body).
- destruct o;exact Good||contradiction.
Qed.
Lemma YfLW {F}(e u:state 64 F)q args kb:FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->lreach Y9g e q u ->YN q(strlit "u256_to_be32")args ->forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof. intros G R Here;unfold Y9g in R;cbn[Yh guestFn_op_tload body]in R;kb_finish R Here G. Qed.
Lemma YfLX {F}(e x z:state 64 F)q args p ls rt r kb:code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->lreach Y9g e q x ->YN q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YfLU x z.
Proof.
intros C Kb Fit R Here En Run Flow.
assert(Cu:code x=Yi)by exact(Ydb _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&A&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YfLW e x q args kb Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=Yi)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Out:Ya entry YQS kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdNg entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Run)as(Gl&W).
split;[exact Gl|intros addr High;apply W;right;lia].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkF 6) (Yh guestFn_u256_to_be32)ltac:(vm_compute;reflexivity)_ z _ Ce Run).
Qed.
End QbDG.
Module QbDH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qff QfX QbD Qaq Qac QeU QbK Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qbb Qa6 Qcn.
Import SourceSemantics.
Import Qah QbCw QzB Qf3 Qa3.
Import QbD QbD0 QT5 QbCz QbCv FrameIterationWork QfD.
Import Qwi Qub Qgz QPj Ql9 Qdu QadR Qff QfX.
Import QNz QbDG QbDF QbCC QfM SiteTracker Qaj.
Definition YfLY f:=YAm f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "get_transient_storage").
Example transient_tail_checked:Ye8 Yqe YfLY Y9g=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfLZ input ctxt s0 k(P:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall x y,Yx y=Yx x ->P x ->P y) -> (forall x y,YfLU x y ->P x ->P y) -> (forall s,mapped s ->forall site f args,YAm f=true ->YN site f args ->YcR Y9g s P site f args) ->Yej QG.entry_call start P Y9g.
Proof.
intros D start Same Scratch Neutral s r z At Ps E Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YfLT input ctxt s0 k s D At)as(kb&sk&Kb&Fit&SkFit&Sk).
refine(YfHn Y9g s P(fun x y H _ _=>Same x y H)YfLY _ Ms transient_tail_checked r z Ps E Flow).
intros site f args Ch Here;apply orb_true_iff in Ch as[Ch|Ch].
- apply orb_true_iff in Ch as[Ch|Ch].
+apply Yug;exact(Neutral s Ms site f args Ch Here).
+apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(YfLX s x y site args p ls rt o kb(proj1 Ms)Kb Fit Reach Here En Run Good)Px).
- apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(YfLV Y9g s sk x p ls rt args o y Ms SkFit Sk site(Yaa _ _ _ _ Reach)En Here Run Good)Px).
Qed.
Lemma YfLa input ctxt s0 k origin ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YH ev ->w2n rec+104<=w2n ev ->Yej QG.entry_call start(fun x=>YdO origin x ev rec)(Yh guestFn_op_tload).
Proof.
intros D start Fr Gap;set(P:=fun x=>YdO origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Ord:forall p,Yeh(effect_function YcP 2)p=true ->Yej QG.entry_call start P p).
{ intros p Ch. apply(YfJm _ start origin ev rec(fun _=>false)2 M Fr Gap ltac:(intros q H;discriminate H)).
apply YdCG;exact Ch. }
apply YbN9;[exact(fun s t=>Ysj origin s t ev rec)| |].
- apply(YkU _ start origin ev rec _(strlit "stack_pop") []M Fr Gap eq_refl);split;reflexivity.
- apply YbN6.
+apply Ord;vm_compute;reflexivity.
+refine(YfLZ input ctxt s0 k P D(fun x y=>Ysj origin x y ev rec)_ _).
*intros x y(G&H);exact(Y8Z origin x y ev rec Fr Gap G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(YkU _ x origin ev rec site f args Mx Fr Gap);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.
Lemma YfLb input ctxt s0 k s t ev rec rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_op_tload)s ->mapped s ->YH ev ->Ya7 s ev rec ->evaluate(Yh guestFn_op_tload,s)=(Some(panSem.Return rv),t) ->spendable t ev+100=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=YaTC(strlit "charge_gas")(n2w 100)Y9g).
change(evaluate(DecCall(strlit "kv")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(YfK8 _ start _ _ fee s t ev rec rv At M Fr St E)as(x&z&Mx&Sx&Bs&Bt&Site&Body).
rewrite<-Bs,<-Bt;refine(YfK4 _ start(n2w 100)Y9g x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@YfKE HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps((V&Cur&Empty&Stack) &Bal);split;[|rewrite(YfJr x1 x2 ev Fr Keeps);exact Bal].
unfold Ya7,YF,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !(YG3 x1 x2 ev Fr Keeps)by lia;now rewrite G. }
refine(proj2(YfLZ input ctxt s0 k P D(fun x z=>YfKF x z _ _ _)_ _ y _ u Reach(conj Sy eq_refl)End I)).
- intros st z0(G&H);exact(Scratch st z0 G H).
- intros st Match;exact(YfJv Y9g st ev rec(spendable y ev)Match Fr).
Qed.
End QbDH.
Module QWg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qar Qa4.
Import SourceSemantics.
Import QRI Ql9 Qxf Qzq QfD QuN QbDD QbE Qar.
Theorem YfLc {F}(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros Fetch M Fr Gap Live Buf Arena Call.
apply(Y7U s t ev rec(n2w 81)Fetch M Fr Gap);[|exact Call].
set(en:=YaY s(n2w 81));intros z r Run Good.
assert(Route:exists c,Yge(n2w 81)dispatcher=Some(c,Some(Ykl(strlit "op_mload"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)))by(vm_compute;reflexivity).
apply(YzY en z _ _ _(fun x=>YdO s x ev rec)r Route(Yxw _ _ Fn)eq_refl M(fun x y=>Ysj s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfLP s(set_locals FEMPTY(dec_clock en))y ev rec o M Fr Gap(conj Live(fun _ _=>eq_refl))Buf Arena Body);destruct o;exact Flow||contradiction.
Qed.
End QWg.
Module Q94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal Qae Qad QY.
Import QZ Qaa Qff QfX QbD Qaq QaU Qac Qaf Qf6 QaF Qaz Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn QaT Q9c Qbw Qq0 Qbl Qdi Q0J Qtz Qfs Qkj QbCw QdZ QfN QbW QgH QC7 QaF QnX Qa7.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfLd {F}(start s:state 64 F)ev rec a v bs site f args:mapped start ->reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->YfID f=true ->YN site f args ->YcR Yz s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Root Fr Gap Cls Bs Lb Room Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(YDD Yz s ev rec a v Ms Fr Gap Cls site f args Stack Here).
- apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Dd Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkF 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
pose proof(YXW en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G&_).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(YXW en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W&Ba&Old).
split;[exact(proj1(Y8Z x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG3 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG3 x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(proj2(YXW en z bs off a ret Bx Of Bound Room Run));exact Old.
Qed.
Lemma YfLe {F}(start s:state 64 F)ev rec l bs site f args:mapped start ->reached QG.entry_call start Yz s ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->YfID f=true ->YN site f args ->YcR Yz s(fun x=>placeP x ev rec l)site f args.
Proof.
intros M Root Fr Gap Bs Lb Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(Y6k Yz s ev rec l Ms Fr Gap site f args Stack Here).
- apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Dd Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkF 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
pose proof(YXW en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G&_).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(YXW en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W&Pl&L88).
split;[exact(proj1(Y8Z x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YG3 x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YG3 x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YG3 x z ev Fr K 88 ltac:(lia));exact L88.
Qed.
Theorem YfLf {F}(start s t:state 64 F)ev rec a bs op:mapped start ->reached QG.entry_call start Yz s ->YfIE op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->Ye9 ev rec a ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Root Check Fetch Fr Gap Cls Hand Bs Lb Room Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfIE,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YGZ _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlE _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yvj Yz s P Transport _(Yp0 _ _ P Transport YfID(fun site f args B H=>YfLd start s ev rec a(memory s a)bs site f args M Root Fr Gap Cls Bs Lb Room B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Theorem YfLg {F}(start s t:state 64 F)ev rec l bs op:mapped start ->reached QG.entry_call start Yz s ->YfIE op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros M Root Check Fetch Fr Gap Bs Lb Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Body Good.
unfold YfIE,Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YGZ _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(YlE _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yvj Yz s P Transport _(Yp0 _ _ P Transport YfID(fun site f args B H=>YfLe start s ev rec l bs site f args M Root Fr Gap Bs Lb B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Import Qa7 QQ QY QaX Qae Qad Qaq Qah Qbl QaT QG QZ QU Qaa Qdh Qac Qaj Qhf Qgr Qag QbY Qab Qau Qfw Qa8 Qat Qdi Qbb QaQ Q8d Qkf QbC Qbi QbCL Qa0.
  Lemma YfLh {F}(s t:state 64 F)bs tx msg fence first owns P:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall row,List.In row(block_rows++[YaJ]) ->Yl t bs(record_offset row)=Yl s bs(record_offset row)) -> (forall hp,Yn s hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->Y7 t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Kh Kb Kt Dom Byte Fields W0.
pose proof(Yrm s bs tx msg fence first owns P Ro Rp)as RU.
apply(Yd3 t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
destruct RU as(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold Yn in*;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(Yly s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away _ _ b len(or_intror Pfx)Seg).
pose proof(YfI9 s hp r bs b len Ready Seg Away).
pose proof Ready as(Base&Width&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' &Pos&End').
apply W;unfold YC in*;lia.
Qed.
Import QQ QG QN QT Qah QJ Qae Qad.
Import Parameters.
Import QQI QLm QfX Qff QsB Qcn Qq0 QgH QZ Qao Qaa QbD Qac QY Qab Qaj Qap QU Qag ProtectedGlobal QaG QaF FrameIterationWork Qaf QaU Qbd Qau Qaq.
  Theorem YfLi {F}(start s t:state 64 F)ev rec op bs:mapped start ->reached QG.entry_call start Yz s ->YfIE op=true ->eval s Yaq=Some(ValWord op) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n bs+72<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Check Fetch Fr Rec Gap St Bs Lb Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye1d s t ev rec _(w2n bs+72)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(YiG Yz s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>Ye1b s x ev rec(w2n bs+72)).
intros z r Run Good.
refine(Yd8r Yz s P(fun x y D0 _ _=>Ye1c s x y ev rec(w2n bs+72)D0)YfID _ Ms 5 op(YaY s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
apply orb_true_iff in B as[Basic|Action].
- destruct(YEI Yz s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Action;subst f.
pose proof(YJ _ _(proj1 Ms)_ _ Visit)as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_);rewrite C in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Dd Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yk6 _(YkF 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en u _ C Body). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
pose proof(YXW en u bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Body)as(G&_).
assert(Keep:forall a,w2n bs+72<=w2n a ->memory u a=memory x a)by(intros a A;exact(proj2(YXW en u bs off a ret Bx Of Bound(or_intror A)Body))).
assert(Field:forall off0,off0<=232 ->Yl u ev off0=Yl x ev off0).
{ intros off0 H;unfold Yl;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.
Import Qzq QL8 QUP QAt QfC QUg Qma Qat QgC QeC QdU Qe0 Qbz.
Import SourceSemantics.
  Lemma YfLj(ev rec x:word 64):YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> ((w2n rec+104<=w2n x/\w2n x<w2n ev/\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->YmS ev rec x/\Ye9 ev rec x/\scratchStart<=w2n x.
Proof.
intros Fe Low Gap X.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]]; [rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
split;[|split;[split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]|exact Sa]].
split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
Qed.
  Theorem YfLk input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfIE op=true ->Y2l op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfLg start a out ev rec l bs op Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfLi start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
pose proof(proj2(YU9 input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC5 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfi a ev rec Act)|exact(Yfi a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
apply(YUv a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YzP a ev rec hp x(Yfi a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfi a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YTM a ev rec base(w2n cap)hp(Yfi a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLj ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Rm:w2n bs+72<=w2n x)by lia.
exact(YfLf start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb(or_intror Rm)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.
Import Qdi.
  Theorem YfLl input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfIE op=true ->Y2l op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) -> (exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88)) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P&Rp&Pfx)C.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfLi start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfKw a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfLh a out bs tx msg fence first owns P Ro Rp Pfx); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Cls:YmS ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf.
split;[left;lia|intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(cbn in I;change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia]. }
assert(Hd:Ye9 ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
assert(Bx:YuS a ev x)by(intros b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;left;lia).
exact(YfLf start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb Rm(conj Sx(conj Bx eq_refl))Call).
+intros hp Hp addr A1 A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yy)with scratchStart in Hi.
unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
exact(Wint addr ltac:(lia)ltac:(lia)).
- exact(proj2(YU9 input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
exact(YfLf start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hand Bs Lb Rm(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Q94.
Module Qmh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qe8 QZ Qaa Qff QfX Qak QbD Qaq QaU Qft QeU Qf6 QaF Qaz Qap Qbn Qaj Qbb Qa6 QLm QsB Qcn.
Import SourceSemantics.
Import FrameIterationWork.
Import Qdu Qff QfX QE8 QdZ Qcn Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QfN QPj Qgz QjT Qe0 Qbq QG QaR Qar Qa4 QRI Qwf Qxf QfD QuN QbD Qfs Qkj.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qe8 QZ Qaa Qff QfX Qak QbD Qaq QaU Qft QeU Qf6 QaF Qaz Qap Qbn Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn ProtectedGlobal.
Import Qa3.
Import Qao Qa6 QfD FrameIterationWork Qex.
Import QHJ.
Import Q8Y Qcl Qbu Qaa Qe8.
Import QbCt QRw QbW Qgz Qdu.
Import QUP QbDD QbDE QbDC QbD9 QbDB QbE Qar Qkj Qfs Qwi QLm Qae5 QsB Qxf QE8.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YfLm {F}(s t:state 64 F)ev(P:state 64 F->Prop)r:mapped s ->YH ev ->YF s ev ->Yae s ev ->YZ s -> (forall x y,Yx y=Yx x ->P x ->P y) -> (forall root site,YN site(strlit "stack_pop")[] ->YcR root s P site(strlit "stack_pop")[]) -> (forall x args p ls rt o u,mapped x ->P x ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yah o ->P u) -> (forall x o z,mapped x ->P x ->evaluate(YfLD,x)=(o,z) ->YaZ o ->P z) ->P s ->evaluate(Yh guestFn_op_mload,s)=(r,t) ->YaZ r ->P t.
Proof.
intros M Fr V Buf Arena Same PopR ChR TailR Ps.
change(evaluate(DecCall(strlit "start")Yht(strlit "stack_pop")[]YfLC,s)=(r,t) ->YaZ r ->P t).
apply(YfJh P Same).
intros b ls rt Enter;pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YGv Look)as ->.
set(node:=DecCall(strlit "start")Yht(strlit "stack_pop")[]YfLC).
split.
- intros v u z o Pop End Flow.
assert(Pu:P u)by exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop I).
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(YDO en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YFR en u ev sp v V Read Pop)as(G&_&Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:Yae x ev).
{ unfold Yae,Y8 in*;cbn zeta in*;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply YdC in Eq;try reflexivity;discriminate);exact Buf. }
assert(Px:P x)by exact(Same u x eq_refl Pu).
assert(Mx:mapped x)by exact(YI _ en u _ Pop M).
assert(Ax:YZ x)by exact(YbJz s x(eq_sym Gx)Arena).
change(evaluate(Seq YfLN YfLD,x)=(o,z))in End.
rewrite(evaluate_eqn(Seq _ _))in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate in End.
assert(Charge:forall o' z',evaluate(YfLN,x)=(o',z') ->YaZ o' ->P z').
{ intros o' z';apply(YfJg P Same).
intros b' ls' sh result u' Enter' Body Good;exact(ChR x _ b' ls' sh result u' Mx Px Bx Ax Enter' Body Good). }
destruct(evaluate(YfLN,x))as[[res|]z']eqn:C in End.
+injection End as<- <-;exact(Charge _ z' C Flow).
+pose proof(Charge _ z' C I)as Pz;pose proof(YI _ x z' _ C Mx)as Mz.
exact(TailR z' o z Mz Pz End Flow).
- intros ex u Pop;exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop eq_refl).
Qed.
  Lemma YfLn {F}(x u:state 64 F)ev rec args p ls rt o:mapped x ->YH ev ->Ya7 x ev rec ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yah o ->Ya7 u ev rec/\(forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals x)k) /\ (forall top,FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord top) ->forall a,w2n top<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) /\ (forall a,w2n a+8<=scratchStart ->memory u a=memory x a).
Proof.
intros M Fr St Buf Arena Enter Run Flow.
destruct(YfL9 x args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
set(entry:=set_locals ls(dec_clock x))in Run.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof St as(V&Cur&Empty& (b0&h0&cap&fp&top&_&_&_&_&_&_&_&Sp&Fp&_&Order&Before)).
pose proof Buf as(fp' &Fp' &Floor&Count&Fit);rewrite Fp in Fp';injection Fp' as<-.
destruct(YfL3 entry u rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_&_&Su).
destruct(YfLQ entry u rv ev(Y8(memory x)ev 24)(Y8(memory x)ev 32)(Y8(memory x)ev 40)fp top base a b c d h i j k M Fr V Base Start Size(Ybt _ _ _)(Ybt _ _ _)(Ybt _ _ _)Fp Sp Fit Order Count Before Floor Arena Run)as(_&_&_&Keys&High&Low).
split;[exact Su|split;[exact Keys|split;[|exact Low]]].
intros top' Sp' addr A N32 N40 N64 N184;rewrite Sp in Sp';injection Sp' as<-;exact(High addr A N32 N40 N64 N184).
- change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(YfL8 entry u ex(proj1 M)Run)as E.
split;[exact(YiI x u ev rec E St)|split;[intros k0 _;rewrite(f_equal snd E:globals u=globals x);reflexivity|split]].
+intros top _ addr _ _ _ _ _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
+intros addr _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
Qed.
  Lemma YfLo {F}(x u:state 64 F)(ev rec top:word 64)(q:N):YH ev ->w2n rec+104<=w2n ev ->w2n top<=w2n rec ->q<=232 ->q<>32 ->q<>40 ->q<>64 ->q<>184 -> (forall a,w2n top<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) ->Yl u ev q=Yl x ev q.
Proof.
intros Fr Gap Tr Q N32 N40 N64 N184 Hu.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
unfold Yl;apply Hu;[rewrite Off by lia;lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
Qed.
Lemma YfLp {F}(e y:state 64 F)ev rec a v o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->cellP e ev rec a v ->evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(YfLm e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(YDD root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W&Ba&Old)Bx Ax En Ru Fl.
destruct(YfLn x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfLA x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
assert(N64:a<>(ev+n2w 64)%w)by(apply(proj2 Cls);cbn;tauto).
assert(N184:a<>(ev+n2w 184)%w)by(apply(proj2 Cls);cbn;tauto).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+intros b0 c0 B0 C0;rewrite(YfLo x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfLo x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(Y4j YfLD x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.
Lemma YfLq {F}(e y:state 64 F)ev rec l o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->placeP e ev rec l ->evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaZ o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(YfLm e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live Run Flow).
- intros root site Here;exact(Y6k root e ev rec l M Fr Gap site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W&Pl&L88)Bx Ax En Ru Fl.
destruct(YfLn x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfLA x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
split;[exact Wu|split].
+intros b0 c0 B0 C0;rewrite(YfLo x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfLo x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Pl b0 c0 B0 C0).
+rewrite(YfLo x u ev rec top 88 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T));exact L88.
- intros x o' z Mx(W&Pl&L88)E Fl.
assert(Ch:Yeh(effect_function YcP 8)YfLD=true)by(vm_compute;reflexivity).
split;[exact(Y1t YfLD x z ev rec 8 o' Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(Yf90 YfLD x z ev rec l 8 o' Ch Mx Fr Gap W Pl L88 E Fl).
Qed.
  Theorem YfLr {F}(s t:state 64 F)ev rec(op:word 64)f body a: (exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) -> (forall o y,evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaZ o ->cellP y ev rec a(memory s a)) ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ye9 ev rec a ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(cost&R)Fn Keep Fetch M Fr Gap Hand Live Call.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(YzY en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Theorem YfLs {F}(s t:state 64 F)ev rec l(op:word 64)f body: (exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) -> (forall o y,evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaZ o ->placeP y ev rec l) ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros(cost&R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(YzY en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
  Definition YfLt:=map strlit["heap_ptr";"bs";"ts";"ev";"cur_cont";"evm_empty"].
Definition YUr {F}(origin x:state 64 F)ev rec:=Ya7 x ev rec/\(forall k,List.In k YfLt ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\ forall a,w2n a+8<=scratchStart ->memory x a=memory origin a.
Lemma YfLu {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->YUr origin x ev rec ->YUr origin y ev rec.
Proof.
intros D(St&Kx&W);split;[exact(YiI x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A;rewrite(f_equal fst D:memory y=memory x);exact(W a A).
Qed.
Lemma YfLv k:List.In k YfLt ->List.In k YSw.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma YfLw k:List.In k YfLt ->List.In k expansion_global_keys.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma YfLx {F} root(st origin:state 64 F)ev rec:mapped st ->YH ev ->forall site f args,YcP f=true ->YN site f args ->YcR root st(fun x=>YUr origin x ev rec)site f args.
Proof.
intros M Fr site f args Ch Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
destruct(YEI root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfLv k I))(Kx k I))(fun a A=>eq_trans(Wu a A)(Wx a A)))).
Qed.
Lemma YfLy {F}(origin e y:state 64 F)ev rec o:mapped e ->YH ev ->Yae e ev ->YZ e ->YUr origin e ev rec ->evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaZ o ->YUr origin y ev rec.
Proof.
intros M Fr Buf Arena Live Run Flow.
set(P:=fun x=>YUr origin x ev rec).
assert(T2:forall x z,Yx z=Yx x ->P x ->P z)by(intros x z E;exact(YfLu origin x z ev rec E)).
assert(T4:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->P x ->P z)by(intros x z E _ _;exact(T2 x z E)).
refine(YfLm e y ev P o M Fr(proj1(proj1 Live))Buf Arena T2 _ _ _ Live Run Flow).
- intros root site Here;exact(YfLx root e origin ev rec M Fr site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(Sx&Kx&Wx)Bx Ax En Ru Fl.
destruct(YfLn x u ev rec args p ls rt o' Mx Fr Sx Bx Ax En Ru Fl)as(Su&Ku&_&Lu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfLw k I))(Kx k I))(fun a A=>eq_trans(Lu a A)(Wx a A)))).
- intros x o' z Mx L E Fl.
assert(Ch:Yeh(effect_function YcP 8)YfLD=true)by(vm_compute;reflexivity).
exact(Yvj YfLD x P T4 _(Yp0 _ _ P T4 YcP(YfLx YfLD x origin ev rec Mx Fr)Mx 8)Mx _ Ch x o' z(reached_root _ _)L E Fl).
Qed.
Lemma YfLz:(exists c,Yge(n2w 81)dispatcher=Some(c,Some(Ykl(strlit "op_mload")))) /\ FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.
Theorem YfM0 {F}(s t:state 64 F)ev rec a:eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct YfLz as(Route&Fn).
apply(YfLr s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YfLp(set_locals FEMPTY(dec_clock(YaY s(n2w 81))))y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.
Theorem YfM1 {F}(s t:state 64 F)ev rec l:eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->YZ s ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct YfLz as(Route&Fn).
apply(YfLs s t ev rec l(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YfLq(set_locals FEMPTY(dec_clock(YaY s(n2w 81))))y ev rec l o M Fr Gap Buf Arena Live Body Flow).
Qed.
Theorem YfM2 {F}(s t:state 64 F)ev rec:eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->Yae s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Buf Arena Call;set(en:=YaY s(n2w 81))in*.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YUr s z ev rec).
{ intros z r Run Good;destruct YfLz as(Route&Fn).
apply(YzY en z _ _ _(fun x=>YUr s x ev rec)r Route(Yxw _ _ Fn)eq_refl M(fun x y=>YfLu s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfLy s(set_locals FEMPTY(dec_clock(YaY s(n2w 81))))y ev rec o M Fr Buf Arena(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfLt)by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yjb)by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YiI z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiI u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX Qae Qad Qaq Qbl QaT QG QZ Qaa Qak Qaj Qhf Qar QbY Qab Qau Qfw Qa8 Qbb QaQ Qkf Qbi QbC Qa0 Qdi QWg QUP QAt Qsf QfC QUg Qma Qat QgC QeC QdU Qe0 Qbz Q94.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YfM3 {F}(a out:state 64 F)root stack ev rec tail l bs tx msg fence first:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a -> (forall owns,Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns) ->Yei a out ev rec -> (forall x,(w2n x=w2n ev+136 \/(w2n rec+104<=w2n x/\w2n x+8<=w2n ev)) ->scratchStart<=w2n x ->YmS ev rec x ->x<>(ev+n2w 0)%w ->Ye9 ev rec x ->YuS a ev x ->memory out x=memory a x) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns&Rt&Res).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab&keys&nodes&ord&tcap&size&stride&T136&_&(O1&O2&O3&O4&O5) &_&Rord&G&_).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h0&c0&fp&top&B&Hh&C&Size&Limit&Floor&Fit&_).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x/\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i&I& ->)];[left;apply Off;lia|right;rewrite Yo by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W as[W|W];[left;exact W|right;split;nia].
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as<-;rewrite C in Cb;injection Cb as<-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(YCc a out ev tab b len T136);[|intros i Ii|exact Seg].
+apply KeepA;left;reflexivity.
+apply KeepA;right;exists i;auto.
- destruct(Ymd _ _ _ _ _ N p r I)as(Above&Fr).
pose proof Ps as(_&Tl2&_).
pose proof(Yfi a p r(Tl2 p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(YCc a out p tab' b len Q136);[|intros i Ii|exact Seg].
+apply KH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply KH;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
  Lemma YfM4 {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall row,List.In row(block_rows++[YaJ]) ->Yl t bs(record_offset row)=Yl s bs(record_offset row)) -> (forall hp,Yn s hp ->forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->Y7 t bs tx msg fence first owns.
Proof.
intros Ro Kh Kb Kt Dom Byte Fields W0.
destruct Ro as(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold Yn in*;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(Yly s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
pose proof Ready as(Base&Width&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' &Pos&End').
apply W;unfold YC in*;lia.
Qed.
Theorem YfM5(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:eval a Yaq=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yae a ev ->YZ a ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfM1 a out ev rec l Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfM2 a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_&Keys&Wint).
pose proof(proj2(YfLc a out ev rec Fetch M Fe Gap Sx Buf Arena Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC5 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfi a ev rec Act)|exact(Yfi a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
apply(YUv a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YzP a ev rec hp x(Yfi a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfi a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YTM a ev rec base(w2n cap)hp(Yfi a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLj ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(YfM0 a out ev rec x Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.
Theorem YfM6(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:eval a Yaq=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Call C.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfM2 a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfM3 a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfM4 a out bs tx msg fence first owns Ro); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yy)with scratchStart in Hi.
unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YfLc a out ev rec Fetch M Fe Gap Sx Buf Arena Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(YfM0 a out ev rec x Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qmh.
Module QTd.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Qab QN QT Qq6 QrP.
Open Scope N_scope.
Definition YfM7(test:N->bool)(r:option(result 64)):bool:=match r with|Some(panSem.Return(RStruct[Val(Word a);Val(Word b);Val(Word c);Val(Word d)]))=>test(w2n(Yhy a b c d)) |_=>false end.
  Local Opaque evaluate Yi guestAst.
Lemma YfM8 {F}(s:state 64 F)test:YfM7 test(fst(evaluate(Yh guestFn_stack_pop,Yj s)))=true ->forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return(Yjv a b c d)),z) ->test(w2n(Yhy a b c d))=true.
Proof.
intros Check z a b c d Run.
destruct(evaluate(Yh guestFn_stack_pop,Yj s))as[r last]eqn:Test.
destruct r as[r|];[destruct r|];try discriminate Check.
lazymatch type of Test with _=(?res,_) =>assert(Good:res<>Some panSem.TimeOut)by discriminate;pose proof(evaluate_add_clock_eq(Yh guestFn_stack_pop)(Yj s)res last(clock(dec_clock s))(conj Test Good))as Lift end.
change(set_clock(clock(Yj s)+clock(dec_clock s))(Yj s))with(set_locals FEMPTY(dec_clock s))in Lift.
rewrite Run in Lift;injection Lift as Eq _;subst.
exact Check.
Qed.
Import Parameters.
Import string.
Import mlstring.
Import Qbu QaG.
Definition YfM9 {F}(s:state 64 F):N:=match FLOOKUP(globals s)(strlit "ev")with Some(Val(Word ev))=>w2n(Y8(memory s)ev 40)|_=>0 end.
Lemma YfMA {F}(s:state 64 F)ev:YF s ev ->YfM9 s=w2n(Y8(memory s)ev 40).
Proof. intro Ev;unfold YfM9;rewrite Ev;reflexivity. Qed.
Definition YfMB {F} wide(s:state 64 F) (cur:word 64):=YfM7(fun off=>(off+(if wide:bool then 32 else 1)<=?w2n cur) || (off+32<=?dimword 64+YfM9 s)) (fst(evaluate(Yh guestFn_stack_pop,Yj s))).
Definition YfMC {F} wide(s:state 64 F)(cur gas:word 64):=w2n gas<18446744073709551615 \/ (if wide:bool then YfMB true s cur=true else True).
Lemma YfMD {F}(s:state 64 F)ev cur gas:YF s ev ->YfMC true s cur gas ->w2n gas<18446744073709551615 \/ (forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return(Yjv a b c d)),z) ->w2n(Yhy a b c d)+32<=w2n cur \/ (w2n(Yhy a b c d)+32<=dimword 64+w2n(Y8(memory s)ev 40) /\ True)).
Proof.
intros Ev[Low|Checked];[now left|right;intros z a b c d Run].
pose proof(YfM8 s _ Checked z a b c d Run)as Fits.
apply Bool.orb_true_iff in Fits;destruct Fits as[Fits|Fits];apply N.leb_le in Fits;[now left|right;split;[rewrite<-(YfMA s ev Ev);exact Fits|exact I]].
Qed.
End QTd.
Module QbDI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qhz.
Open Scope N_scope.
Import Q9h.
Local Opaque Yi evaluate.
Import QtJ Qa0a Q1e.
Import Qa0y QfR QaZ.
Import asm.
Import lemmas.
Import QfA.
Import SourceSemantics.
Import alignment.
Import QfA QJ.
Import SourceSemantics Parameters.
Lemma YfME {F} dst rhs(s t:state 64 F)addr:mapped s ->eval s dst=Some(ValWord addr) ->evaluate(StoreByte dst rhs,s)=(None,t) ->sourceBase<=w2n addr<heapEnd.
Proof.
intros M A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
destruct(eval s rhs)as[[[v]| | ]|];try discriminate E.
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory s(byte_align addr));destruct(classical_dec _)as[D|];try discriminate E.
apply Ya24;rewrite<-(proj2 M);exact D.
Qed.
Lemma YfMF {F} dst rhs(s t:state 64 F)(base off:word 64):mapped s ->eval s dst=Some(ValWord(base+off)%w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->heapEnd<=w2n off ->dimword 64<=w2n base+w2n off.
Proof.
intros M A E High;pose proof(YfME _ _ _ _ _ M A E)as(_&Limit).
destruct(N.lt_ge_cases(w2n base+w2n off)(dimword 64))as[Small|Wrap];[|lia].
unfold word_add in Limit;rewrite w2n_n2w,N.mod_small in Limit by exact Small;lia.
Qed.
End QbDI.
Module QbDJ.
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
Import QT QZ Qao QQ QbE Qcl Qbu Qf3 Qa6 QaG.
Open Scope N_scope.
Import Ql9 Qgz Qub Qbb Qa3.
Import asm.
Import extra.
Import QarP Q9i Qard QJ Qac Qcl Qbm QiF Qc2 QTd QbDI.
Lemma YfMG {F}(origin en s t:state 64 F)ev rec cur gas q:mapped en ->YH ev ->YF en ev ->Yl en ev 32=Word cur ->Yl en ev 64=Word gas ->YfMC false en cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->reached YdHv en q s ->YdHx q=true ->w2n rec+104<=w2n ev ->YdO origin s ev rec ->Yae s ev ->evaluate(q,s)=(None,t) ->YdO origin t ev rec/\Yae t ev/\ spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark Gap Bank Buf Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ye2P en s q ev cur gas M Fr Ev Len Gas Al Limit At Mark)as(-> &len&off&L32&Off&Bound).
destruct ms_shape as(_&_&_&_&_&_&Store&_);rewrite Store in Run.
set(mem:=Y8(memory s)ev 24).
assert(B:Yl s ev 24=Word mem)by apply Ybt.
pose proof(Ye4 s ev 24 mem(proj1(proj1(proj1 Bank)))(Ycn s ev 24 Ms Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[YgZ 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(YgZ 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct Bound as[Bound|Wrap].
2:{ exact(Ye1x origin s t ev rec(mem+off)%w _ _ Fr Gap Bank Buf Dst(Ye1y origin s ev rec off Bank Buf(YfMF _ _ s t mem off Ms Dst Run Wrap))Run). }
refine(Ye1z origin s t ev rec off _ _ Fr Gap Bank Buf Dst _ Run).
unfold Y8;unfold Yl in L32;rewrite L32;exact Bound.
Qed.
End QbDJ.
Module QGa.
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
Import QT QZ Qao QQ QbE Qcl Qbu Qf3 Qar Qa6 QaG.
Open Scope N_scope.
Import Ql9 Qgz Qub QdS Qbb Qa3.
Import asm.
Import extra.
Import Q9i Qard QJ Qac Qcl.
Import QbD8 QbDC QbDB Q8Y Qdu Qbn QaU QNz QbD QHJ Qak Qa2 Qb9 ProtectedGlobal Qaq Qq0 QTp Qaj.
Definition YjC {F}(origin x:state 64 F)ev rec:=YdO origin x ev rec/\Yae x ev/\YZ x.
Lemma YDK {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->YjC origin x ev rec ->YjC origin y ev rec.
Proof.
intros D(B&P&A);split;[exact(Ysj origin x y ev rec D B)|split].
- exact(Yee x y ev D P).
- exact(YbJz x y(eq_sym(f_equal snd D))A).
Qed.
Lemma YfMH {F}(origin s t:state 64 F)ev rec args p ls rt r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjC origin s ev rec ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YjC origin t ev rec.
Proof.
intros M Fr Gap(Bank&Buf&Arena)Enter E Flow.
split;[exact(YfLA origin s t ev rec args p ls rt r M Fr Gap Bank Buf Arena Enter E Flow)|].
split;[exact(proj2(YfLB s t ev rec args p ls rt r M Fr(conj(proj1(proj1 Bank))Buf)Arena Enter E Flow))|].
destruct(YfL9 s args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
set(en:=set_locals ls(dec_clock s))in E.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- destruct Buf as(fp&Fp&Floor&Count&Fit).
destruct Bank as(( (Ev&_&_&b0&h0&cap&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&Roof) &_) &_).
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfL2 en t rv ev(Y8(memory s)ev 24)(Y8(memory s)ev 32)(Y8(memory s)ev 40)fp top base a b c d h i j k M Fr Ev Base Start Size(Ybt _ _ _)(Ybt _ _ _)(Ybt _ _ _)Fp Sp Fit Ord Count Roof E)as(_&_&A&_);exact(A Arena).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YbJz en t(eq_sym(f_equal snd(YfL8 en t ex(proj1 M)E)))Arena).
Qed.
Definition YfMI f:=YdB(map strlit["stack_pop";"pc_add";"charge_with_memory"])f.
Lemma YfMJ {F}(s t:state 64 F)f args p ls rt r: (f=strlit "stack_pop" \/f=strlit "pc_add") ->mapped s ->YZ s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->YZ t.
Proof.
intros Name M(hp&fp&sp& (Hp&Fp&Sp) &Order) (vs&_&L&_)E.
rewrite(proj1 M)in L;exists hp,fp,sp;split;[|exact Order].
assert(K:forall key:mlstring,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key In;refine(YbK key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->| ->];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
unfold YaI;rewrite !K by(cbn;auto);auto.
Qed.
Lemma YfMK {F} root(start origin:state 64 F)ev rec site f args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YfMI f=true ->YN site f args ->YcR root start(fun x=>YjC origin x ev rec)site f args.
Proof.
intros M Fr Gap H Here x p ls rt r y At Live Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply Ym0 in H;destruct H as[<-|[<-|[<-|[]]]].
- pose proof Live as(B&Buf&A);split.
+exact(YkU root start origin ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r y At B Enter E Flow).
+split;[|exact(YfMJ x y _ args p ls rt r(or_introl eq_refl)Mx A Enter E)].
destruct Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv L)as ->.
exact(Ydc0(set_locals ls(dec_clock x))y ev r Mx Fr(proj1(proj1(proj1 B)))E Flow Buf).
- pose proof Live as(B&Buf&A);split.
+exact(YkU root start origin ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r y At B Enter E Flow).
+split;[exact(Ydbz x y(strlit "pc_add")args p ls rt ev r eq_refl Mx(proj1(proj1(proj1 B)))Enter E Buf)|exact(YfMJ x y _ args p ls rt r(or_intror eq_refl)Mx A Enter E)].
- exact(YfMH origin x y ev rec args p ls rt r Mx Fr Gap Live Enter E Flow).
Qed.
Import QbDJ QTd.
Lemma YfML {F}(origin s:state 64 F)ev rec cur gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMC false s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->forall q,YdHx q=true ->forall x res y,reached YdHv s q x ->YjC origin x ev rec ->evaluate(q,x)=(res,y) ->YaZ res ->YjC origin y ev rec/\spendable y ev=spendable x ev.
Proof.
intros M Fr Gap Ev L G Fund Align Roof.
intros q Mark x res y At(B&Buf&A)Step Good.
pose proof(Ye2P s x q ev cur gas M Fr Ev L G Align Roof At Mark)as(Shape&_).
subst q;pose proof Step as Raw;destruct ms_shape as(_&_&_&_&_&_&Store&_);rewrite Store in Step.
assert(NoneRes:res=None).
{ destruct res as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QTp.Ydoj x y rv _ _ Step).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yk6 _(YkF 0)YdHw eq_refl x y _(proj1(path_mapped _ _ _ _ M At))Raw). }
subst res;destruct(YfMG origin s x y ev rec cur gas YdHw M Fr Ev L G Fund Align Roof At Mark Gap B Buf Raw)as(Keep&Layout&GasSame).
split;[|exact GasSame];split;[exact Keep|split;[exact Layout|]].
rewrite(evaluate_eqn(StoreByte _ _))in Step;cbn[evaluate_body]in Step.
repeat match type of Step with context[match ?v with _=>_ end]=>destruct v in Step;try discriminate end;injection Step as<-;exact A.
Qed.
End QGa.
Module QbDK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qa6 RunInvCont.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qhm Qbb Qo7 Qgb Qam QaI Qbe Qab Qax.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Import Qq1 QbDI QfA QaI QaA QwU QdF.
Import Parameters.
Lemma YfMM {F}(s t:state 64 F)key w p x tail ret:mapped s ->Ya s key p ->Ya s w x ->evaluate(Seq(panLang.Store(Var Local key)(Var Local w))tail,s)=(Some(panSem.Return ret),t) ->w2n p<heapEnd.
Proof.
intros M A X E;destruct(YcV _ _ _ _ _ _ E)as(u&W&_).
destruct(YbQ s u(Var Local key)(Var Local w)p x A X W)as(D&_);rewrite(proj2 M)in D;pose proof(YCD _ D);lia.
Qed.
Lemma YfMN {F}(s t:state 64 F)key arg p tail ret:mapped s ->Ya s key p ->key<>strlit "w" ->evaluate(DecCall(strlit "w")One(strlit "bswap64")[arg] (Seq(panLang.Store(Var Local key)(Var Local(strlit "w")))tail),s)=(Some(panSem.Return ret),t) ->w2n p<heapEnd.
Proof.
intros M P Ne E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&b&ls&sh&rv&z&u&_&L&Call&Run&_).
assert(Fn:FLOOKUP Yi(strlit "bswap64")=Some([(strlit "x",One)],(Yh guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(Yaf6 _ _ _ Call)as(x& ->).
lazymatch type of Run with evaluate(_,?st)=_=>eapply(YfMM st _ key _ p x);[exact(YI _ _ _ _ Call M)|apply Yat;[congruence|exact P]|apply YaT|exact Run]end.
Qed.
Lemma YfMO {F} f body(s t:state 64 F)dst value tail ret p:FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->mapped s ->eval s dst=Some(ValWord p) -> (forall(u z:state 64 F)rv,mapped u ->Ya u(strlit "p")p ->evaluate(body,u)=(Some(panSem.Return rv),z) ->w2n p<heapEnd) ->evaluate(Seq(Call(Some(None,None))f[dst;value])tail,s)=(Some(panSem.Return ret),t) ->w2n p<heapEnd.
Proof.
intros Fn M D Bound E;destruct(Yrk _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&Args&L&Call&Run).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);try discriminate Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Bound en z rv M eq_refl Call)end.
Qed.
Lemma YfMP {F}(s t:state 64 F)p rv:mapped s ->Ya s(strlit "p")p ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P E;unfold Yh in E;cbn[guestFn_st_be32 body]in E.
lazymatch type of E with evaluate(Seq(StoreByte ?dst ?v)_,_)=_=>destruct(YdA _ _ _ _ _(fun a b r R=>Y3h(StoreByte dst v)eq_refl a b _ R)E)as(u&Write&_);exact(proj2(YfME dst v s u p M P Write))end.
Qed.
Lemma YfMQ {F}(s t:state 64 F)p rv:mapped s ->Ya s(strlit "p")p ->evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P Run;cbv[Yh guestFn_st_be64 body]in Run;fold YafA in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>destruct(eval s g)as[[[v]| | ]|]in Run end;try discriminate Run.
destruct(negb _)in Run.
- destruct(evaluate(YafA,s))as[[r|]z]eqn:R in Run.
+injection Run as -> ->;exact(YfMN s t(strlit "p")_ p _ rv M P ltac:(discriminate)R).
+exfalso;exact(YafC _ _ _ _ _ _ _ _ _ R).
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
eapply(YfMO _ _ s t(Var Local(strlit "p"))_ _ rv p Yaf9 M P);[intros;eapply YfMP;eassumption|exact Run].
Qed.
Theorem YfMR {F}(s t:state 64 F)p rv:mapped s ->Ya s YQS p ->evaluate(YdNT,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P E;change(evaluate(Seq YdNU YdNV,s)=(Some(panSem.Return rv),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YdNU,s))as[o u]eqn:H.
pose proof H as H0;cbv[YdNU YdNT Yh guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;try(injection H0 as<- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(YdNd,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(YfMN s t YQS _ p _ rv M P ltac:(discriminate)H0)|].
exfalso;cbv[YdNd YdNU YdNT Yh guestFn_u256_to_be32 body]in H0;refine(YdNc _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as<- <-.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
eapply(YfMO _ _ s t(Var Local YQS)_ _ rv p Fn M P);[intros;eapply YfMQ;eassumption|exact E].
Qed.
End QbDK.
Module QbDL.
Import Base.
Import words.
Import lemmas.
Import Parameters.
Open Scope N_scope.
Lemma YfMS(base off:word 64)cap:heapEnd<=w2n off ->w2n(base+off)%w<heapEnd ->w2n off+32<=dimword 64+cap ->w2n(base+off)%w+32<=w2n base+cap.
Proof.
intros Big Mapped Span;pose proof(w2n_lt base)as B;pose proof(w2n_lt off)as O.
unfold word_add in*;rewrite w2n_n2w in*.
destruct(N.lt_ge_cases(w2n base+w2n off)(dimword 64))as[Small|Wrap].
- rewrite N.mod_small in Mapped by exact Small;lia.
- replace(w2n base+w2n off)with((w2n base+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
End QbDL.
Module QbDM.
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
Import QN QT QU Qaa QZ Qao QQ Qcl Qbu Qf3 Qa6 QaG.
Open Scope N_scope.
Import Qgz Qub QdS Qbb Qa3.
Import asm.
Import extra.
Import QarP Q9i Qard QJ Qac Qcl Qbm QiF Qc2 QGa QbCh QbCk Qq1 Qhm Qo7 Qq0 QaA Qbn.
Local Opaque evaluate Yi guestAst.
Lemma YfMT {F}(origin s t:state 64 F)ev rec start size:YH ev ->w2n rec+104<=w2n ev ->YjC origin s ev rec ->start+size<=w2n(Y8(memory s)ev 24)+w2n(Y8(memory s)ev 40) ->YQf s t start size ->YjC origin t ev rec/\spendable t ev=spendable s ev.
Proof.
intros Fr Gap(Live&Buf&Arena)To(G&W).
pose proof Buf as(fp&Fp&Floor&Length&Fit).
pose proof Live as(((_&_&_&base&height&capacity&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&_) & (unused&cap&top' &_&_&Sp' &Side&_) &_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->Yl t ev i=Yl s ev i).
{ intros;apply High;rewrite Yo;[lia|];destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[split;[exact(Ye1w origin s t ev rec Fr Gap G High Live)|split]|].
- apply(Yjs s t ev);[now rewrite G|intros i I;apply Field;unfold YnG in I;lia|exact Buf].
- exact(Q8Y.YbJz s t(eq_sym G)Arena).
- unfold spendable,Qa3.Ybn;rewrite !Field by lia;reflexivity.
Qed.
Import QTd QbDK QbDL.
Lemma YfMU {F}(origin s:state 64 F)ev rec cur gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMC true s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->forall q,YfJ3 q=true ->forall y r fin,reached wide_body s q y ->YjC origin y ev rec ->evaluate(q,y)=(r,fin) ->YaZ r ->YjC origin fin ev rec/\spendable fin ev=spendable y ev.
Proof.
intros M Fr Gap Ev Len Gas Funds Align Limit q Check y r fin Y Live Body Flow.
destruct(YfJL(fun _=>True)s y q ev cur gas M Fr Ev Len Gas(YfMD s ev cur gas Ev Funds)Align Limit Y Check)as(-> &len&off&L32&Off&Bound).
pose proof Live as(L&Buf&_).
set(mem:=Y8(memory y)ev 24).
assert(B:Yl y ev 24=Word mem)by apply Ybt.
pose proof(path_mapped _ _ _ _ M Y)as My.
pose proof(Ye4 y ev 24 mem(proj1(proj1(proj1 L)))(Ycn y ev 24 My Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval y(Op asm.Add[YgZ 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(YgZ 24)as lhs eqn:Def;assert(R:eval y lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(RunNormal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 7)YfJ2 ltac:(vm_compute;reflexivity)y fin _(proj1 My)Body). }
destruct(YbM _ _ _ _ _ Body RunNormal)as(vs&p&ls&rt&rv&endStore&Args&Look&Emit& -> & ->).
assert(Sign:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",quad);(strlit "out",One)],(YdNT,One)))by(vm_compute;reflexivity).
assert(Values:exists v,vs=[v;ValWord(mem+off)%w]).
{ change(extra.OPT_MMAP(eval y)[Var Local(strlit "value");Op asm.Add[YgZ 24;Var Local(strlit "s")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval y(Var Local(strlit "value")));try discriminate Args;injection Args as<-;eauto. }
destruct Values as(v& ->);unfold lookup_code in Look;rewrite(proj1 My),Sign in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Emit with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(AtOut:Ya entry YQS(mem+off)%w)by(unfold entry,YQS,Ya;cbn;reflexivity).
assert(LenW:Y8(memory y)ev 32=len)by(unfold Y8;unfold Yl in L32;rewrite L32;reflexivity).
pose proof(YfMR entry endStore(mem+off)%w rv My AtOut Emit)as MappedDst.
assert(Inside:w2n(mem+off)%w+32<=w2n mem+w2n(Y8(memory y)ev 40)).
{ destruct Bound as[Inside|(Huge&Span&_)].
- assert(Sum:w2n(mem+off)%w=w2n mem+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yo.
destruct Buf as(fp&_&_&LenOk&CapOk);rewrite LenW in LenOk;unfold mem;pose proof(w2n_lt fp);lia. }
rewrite Sum;destruct Buf as(fp&_&_&LenOk&CapOk);rewrite LenW in LenOk;lia.
- exact(YfMS mem off _ Huge MappedDst Span). }
assert(Fit:w2n(mem+off)%w+32<=dimword 64)by(change Parameters.heapEnd with 33806089704 in MappedDst;change(dimword 64)with 18446744073709551616;lia).
pose proof(YdNg entry endStore(mem+off)%w rv(proj1 My)AtOut Fit Emit)as Write.
exact(YfMT origin y(set_locals(locals y)endStore)ev rec _ _ Fr Gap Live Inside Write).
Qed.
End QbDM.
Module QbDN.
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
Import QN QT QZ Qao QQ Qf3 Qa6 QaG.
Open Scope N_scope.
Import Qgz Qub Qbb Qa3.
Import asm.
Import extra.
Import Q9i Qard QJ QGa QbCh QbCk Qo7 Qbn.
Local Opaque evaluate Yi guestAst.
Import QbDM QBj.
Definition YfMV(wide:bool):=if wide then wide_body else YdHv.
Definition YfMW(wide:bool):=if wide then YfJ3 else YdHx.
Definition YfMX(wide:bool):word 64:=if wide then n2w 32 else n2w 1.
Definition YfMY wide:=panLang.Call(Some(None,None))(strlit "charge_with_memory") [panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(YfMX wide);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]].
Definition YfMZ(wide:bool):=if wide then YfJH else ms_t3.
Definition YfMa wide:=Seq(YfMY wide)(YfMZ wide).
Definition YfMb wide:=DecCall(strlit "value")quad(strlit "stack_pop")[](YfMa wide).
Lemma YfMc wide:YfMV wide=DecCall(strlit "start")quad(strlit "stack_pop")[](YfMb wide).
Proof. destruct wide;reflexivity. Qed.
Import QTd.
Lemma YfMd {F} wide(origin s:state 64 F)ev rec cur gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMC wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->forall q,YfMW wide q=true ->forall y r fin,reached(YfMV wide)s q y ->YjC origin y ev rec ->evaluate(q,y)=(r,fin) ->YaZ r ->YjC origin fin ev rec/\spendable fin ev=spendable y ev.
Proof. destruct wide;[apply YfMU|apply YfML]. Qed.
Theorem YfMe {F} wide(origin s t:state 64 F)ev rec cur gas r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjC origin s ev rec ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMC wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(YfMV wide,s)=(r,t) ->YaZ r ->YjC origin t ev rec.
Proof.
intros M Fr Gap Live L G Fund Align Roof E Flow.
pose proof Live as(Bank&_).
set(P:=fun x=>YjC origin x ev rec).
refine(YBB(YfMV wide)s P(fun x y D _ _=>YDK origin x y ev rec D)YfMI(fun q f args=>YfMK _ s origin ev rec q f args M Fr Gap)M(YfMW wide)_(YfMV wide)ltac:(destruct wide;vm_compute;reflexivity)s r t(reached_root _ _)Live E Flow).
intros q Mark x res y At B Step Good.
exact(proj1(YfMd wide origin s ev rec cur gas M Fr Gap(proj1(proj1(proj1 Bank)))L G Fund Align Roof q Mark x res y At B Step Good)).
Qed.
End QbDN.
Module QGv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ QaU QaF.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qbq QaR Qar Qa4.
Import SourceSemantics.
Import QRI Ql9 Qxf Qzq QfD QuN QbE Qar QGa QGK QbDN.
Definition Y8n(wide:bool):N:=if wide then 82 else 83.
Definition YfMf(wide:bool):=if wide then strlit "op_mstore" else strlit "op_mstore8".
Lemma YfMg wide:exists c,Yge(n2w(Y8n wide))dispatcher=Some(c,Some(Ykl(YfMf wide))).
Proof. destruct wide;vm_compute;eexists;reflexivity. Qed.
Lemma YfMh wide:FLOOKUP Yi(YfMf wide)=Some([],(YfMV wide,One)).
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QTd.
Theorem YfMi {F} wide(s t:state 64 F)ev rec cur gas:eval s Yaq=Some(ValWord(n2w(Y8n wide))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->YfMC wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yae t ev.
Proof.
intros Fetch M Fr Gap L Buf Arena Len Gas Cap Al Limit Call.
set(en:=YaY s(n2w(Y8n wide))).
pose proof(YfMg wide)as Route;pose proof(YfMh wide)as Fn.
assert(Body:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YjC s z ev rec).
{ intros z r Run Good.
apply(YzY en z _ _ _(fun x=>YjC s x ev rec)r Route(Yxw _ _ Fn)eq_refl M(fun x y=>YDK s x y ev rec));[|exact Run|exact Good].
intros y o E Flow.
apply(YfMe wide s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o M Fr Gap(conj(conj L(fun _ _=>eq_refl))(conj Buf Arena))Len Gas Cap Al Limit E).
destruct o;exact Flow||contradiction. }
split.
- apply(Y7U s t ev rec(n2w(Y8n wide))Fetch M Fr Gap);[|exact Call].
intros z r Run Good;exact(proj1(Body z r Run Good)).
- refine(proj2(YdcZ s t ev rec(n2w(Y8n wide))Fetch M Fr Gap(conj(proj1 L)Buf)_ Call)).
intros z r Run Good;destruct(Body z r Run Good)as((Stack&_) &Layout&_);exact(conj(proj1 Stack)Layout).
Qed.
Theorem YfMj {F} wide(s t:state 64 F)ev rec cur gas:eval s Yaq=Some(ValWord(n2w(Y8n wide))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yae t ev.
Proof. intros;eapply(YfMi wide s t ev rec cur gas);eauto;now left. Qed.
Theorem YfMk {F}(s t:state 64 F)ev rec cur gas:eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec/\Yae t ev.
Proof. apply(YfMj false s t ev rec cur gas). Qed.
End QGv.
Module Qmp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb9 Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QZ Qaa QbD Qaq QaU Qac Qft QeU Qf6 QaF Qaz Qap Qbn Qaj Qbb Qa6 QsB Qcn.
Import SourceSemantics.
Import QaZ FrameIterationWork.
Import Qdu QE8 QdZ Qcn Qbm Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QPj Qgz QjT Qe0 Qbq QG QaR Qar Qa4 QRI Qwf Qxf QuN QbD Qfs Qkj.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
Import Ast.
Import QT QN QU Qb9 Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QZ Qaa QbD Qaq QaU Qac Qft QeU Qf6 QaF Qaz Qap Qbn Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn ProtectedGlobal.
Import Qa3.
Import Qao Qa6 FrameIterationWork Qex.
Import Qcl Qbu Qaa.
Import QbW Qgz Qdu.
Import QUP QbDC QbE Qar Qkj Qfs Qwi QsB Qxf QE8.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qmh QGa QGv QBj QN QT QU Qaa QZ Qao QQ QbE Qbu Qar Qcn Qa6 QaG Qgz Qub QbW Qbb Qa3 Q9i Qard QJ Qac Qcl Qbm QiF Qc2 QTd.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qq0 QTp.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma buffer_below_rec {F}(x:state 64 F)ev rec:Yae x ev ->YaC x ev rec ->scratchStart<=w2n(Y8(memory x)ev 24) /\w2n(Y8(memory x)ev 24)+w2n(Y8(memory x)ev 32)<=w2n rec.
Proof.
intros(fp&Fp&Floor&Length&Cap)((V&Cur&Empty& (b0&h0&cap&fp' &top&_&_&_&_&_&_&_&Sp&Fp' &_&Order&Before)) & (bb&cc&top' &Bb&Cc&T&Tr&_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in T;injection T as<-.
split;[exact Floor|lia].
Qed.
  Lemma YfMl {F}(en s t:state 64 F)ev cur gas q:mapped en ->YH ev ->YF en ev ->Yl en ev 32=Word cur ->Yl en ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->reached YdHv en q s ->YdHx q=true ->YF s ev ->Yae s ev ->evaluate(q,s)=(None,t) ->globals t=globals s/\YdV s t(w2n(Y8(memory s)ev 24))(w2n(Y8(memory s)ev 32)).
Proof.
intros M Fr Ev Len Gas G2 Al Limit At Mark Vs Buf Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ye2R en s q ev cur gas M Fr Ev Len Gas G2 Al Limit At Mark)as(-> &len&off&L32&Off&Lt).
destruct ms_shape as(_&_&_&_&_&_&Store&_);rewrite Store in Run.
set(mem:=Y8(memory s)ev 24).
assert(B:Yl s ev 24=Word mem)by apply Ybt.
pose proof(Ye4 s ev 24 mem Vs(Ycn s ev 24 Ms Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[YgZ 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(YgZ 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof Buf as(fp&Fp&Floor&Length&Cap).
assert(LenW:Y8(memory s)ev 32=len)by(unfold Y8;unfold Yl in L32;rewrite L32;reflexivity).
rewrite LenW in Length.
assert(Sum:w2n(mem+off)%w=w2n mem+w2n off)by(rewrite<-(n2w_w2n off)at 1;apply Yo;pose proof(w2n_lt fp);unfold mem in*;lia).
assert(Range:w2n mem<=w2n(mem+off)%w<w2n mem+w2n(Y8(memory s)ev 32))by(rewrite Sum,LenW;lia).
destruct(YF5 _ _ s t(mem+off)%w(w2n mem)(w2n(Y8(memory s)ev 32))Dst Range Run)as(_&G&W).
exact(conj G W).
Qed.
  Lemma YfMm {F}(s t:state 64 F)ev rec origin cur gas(P:state 64 F->Prop)r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd -> (forall x y,Yx y=Yx x ->P x ->P y) -> (forall root site f args,YcP f=true ->YN site f args ->YcR root s P site f args) -> (forall x args p ls rt o u,mapped x ->P x ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yah o ->P u) -> (forall x y,globals y=globals x ->YdV x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaC x ev rec ->YaC y ev rec ->P x ->P y) ->P s ->YjC origin s ev rec ->evaluate(YdHv,s)=(r,t) ->YaZ r ->P t.
Proof.
intros M Fr Gap Ev L G G2 Al Roof Same HS HC HW Ps Bs E Flow.
set(Q:=fun x=>P x/\YjC origin x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y D _ _(Px&Bx);exact(conj(Same x y D Px)(YDK origin x y ev rec D Bx))).
assert(Fund:YfMC false s cur gas)by(left;lia).
refine(proj1(YBB YdHv s Q T YfMI _ M YdHx _ YdHv ltac:(vm_compute;reflexivity)s r t(reached_root _ _)(conj Ps Bs)E Flow)).
- intros site f args H Here x p ls rt o y At(Px&Bx)Enter Run Fl.
split;[|exact(YfMK YdHv s origin ev rec site f args M Fr Gap H Here x p ls rt o y At Bx Enter Run Fl)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof H as H';apply Ym0 in H';destruct H' as[<-|[<-|[<-|[]]]].
+exact(HS YdHv site(strlit "stack_pop")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+exact(HS YdHv site(strlit "pc_add")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+exact(HC x args p ls rt o y Mx Px(proj1(proj2 Bx))(proj2(proj2 Bx))Enter Run Fl).
- intros q Mark x res y At(Px&Bx)Step Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Bx as(Bk&Buf&A).
pose proof(YfML origin s ev rec cur gas M Fr Gap Ev L G Fund Al Roof q Mark x res y At Bx Step Good)as(By&_).
destruct(Ye2P s x q ev cur gas M Fr Ev L G Al Roof At Mark)as(Shape&_).
subst q;pose proof Step as Raw;destruct ms_shape as(_&_&_&_&_&_&Store&_);rewrite Store in Step.
assert(NoneRes:res=None).
{ destruct res as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QTp.Ydoj x y rv _ _ Step).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yk6 _(YkF 0)YdHw eq_refl x y _(proj1 Mx)Raw). }
subst res.
destruct(YfMl s x y ev cur gas YdHw M Fr Ev L G G2 Al Roof At Mark(proj1(proj1(proj1 Bk)))Buf Raw)as(Gl&W).
split;[exact(HW x y Gl W Buf(proj1 Bk)(proj1(proj1 By))Px)|exact By].
Qed.
  Lemma YfMn {F}(x u:state 64 F)ev rec a v args p ls rt o:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->cellP x ev rec a v ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yah o ->cellP u ev rec a v.
Proof.
intros Mx Fr Gap Cls Ra N32 N40(W&Ba&Old)Bx Ax En Ru Fl.
destruct(YfLn x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfLA x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
assert(N64:a<>(ev+n2w 64)%w)by(apply(proj2 Cls);cbn;tauto).
assert(N184:a<>(ev+n2w 184)%w)by(apply(proj2 Cls);cbn;tauto).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(YfLo x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfLo x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
- rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
Qed.
Lemma YfMo {F}(x u:state 64 F)ev rec l args p ls rt o:mapped x ->YH ev ->w2n rec+104<=w2n ev ->placeP x ev rec l ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yah o ->placeP u ev rec l.
Proof.
intros Mx Fr Gap(W&Pl&L88)Bx Ax En Ru Fl.
destruct(YfLn x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfLA x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(YfLo x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfLo x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Pl b0 c0 B0 C0).
- rewrite(YfLo x u ev rec top 88 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T));exact L88.
Qed.
Lemma YfMp {F}(origin x u:state 64 F)ev rec args p ls rt o:mapped x ->YH ev ->YUr origin x ev rec ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yah o ->YUr origin u ev rec.
Proof.
intros Mx Fr(Sx&Kx&Wx)Bx Ax En Ru Fl.
destruct(YfLn x u ev rec args p ls rt o Mx Fr Sx Bx Ax En Ru Fl)as(Su&Ku&_&Lu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfLw k I))(Kx k I))(fun a A=>eq_trans(Lu a A)(Wx a A)))).
Qed.
  Lemma YfMq {F}(x y:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YdV x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaC x ev rec ->forall q,q<=232 ->Yl y ev q=Yl x ev q.
Proof.
intros Fr Gap W Buf Sx q Q.
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo&Hi).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
unfold Yl;apply W;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YfMr {F}(x y:state 64 F)ev rec a v:YH ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->globals y=globals x ->YdV x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaC x ev rec ->YaC y ev rec ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Fr Gap Ra G W Buf Sx Sy(_&Ba&Old).
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo&Hi).
pose proof(YfMq x y ev rec Fr Gap W Buf Sx)as Fk.
split;[exact Sy|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite W by(right;lia);exact Old]].
Qed.
Lemma YfMs {F}(x y:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->globals y=globals x ->YdV x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaC x ev rec ->YaC y ev rec ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Fr Gap G W Buf Sx Sy(_&Pl&L88).
pose proof(YfMq x y ev rec Fr Gap W Buf Sx)as Fk.
split;[exact Sy|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Pl b0 c0 B0 C0)|rewrite Fk by lia;exact L88]].
Qed.
Lemma YfMt {F}(origin x y:state 64 F)ev rec:globals y=globals x ->YdV x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaC x ev rec ->YaC y ev rec ->YUr origin x ev rec ->YUr origin y ev rec.
Proof.
intros G W Buf Sx Sy(_&Kx&Wx).
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo&Hi).
split;[exact(proj1 Sy)|split;[intros k I;rewrite G;exact(Kx k I)|intros a A;rewrite W by(left;lia);exact(Wx a A)]].
Qed.
Lemma YfMu {F}(e y:state 64 F)ev rec a v cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->cellP e ev rec a v ->evaluate(YdHv,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfMm e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YDD root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfMn x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMr x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Lemma YfMv {F}(e y:state 64 F)ev rec l cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->placeP e ev rec l ->evaluate(YdHv,e)=(o,y) ->YaZ o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfMm e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Y6k root e ev rec l M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfMo x u ev rec l args p ls rt o' Mx Fr Gap Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMs x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.
Lemma YfMw {F}(origin e y:state 64 F)ev rec cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaC e ev rec ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->YUr origin e ev rec ->evaluate(YdHv,e)=(o,y) ->YaZ o ->YUr origin y ev rec.
Proof.
intros M Fr Gap Sx Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfMm e y ev rec e cur gas _ o M Fr Gap(proj1(proj1 Live))L G G2 Al Roof(fun x z E=>YfLu origin x z ev rec E)_ _ _ Live(conj(conj Sx(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YfLx root e origin ev rec M Fr site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfMp origin x u ev rec args p ls rt o' Mx Fr Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx' Sz Px;exact(YfMt origin x z ev rec Gl W Bx Sx' Sz Px).
Qed.
Theorem YfMx {F}(s t:state 64 F)ev rec a cur gas:eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(YfLr s t ev rec(n2w 83)_ _ a(YfMg false)(YfMh false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YfMu(set_locals FEMPTY(dec_clock(YaY s(n2w 83))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Theorem YfMy {F}(s t:state 64 F)ev rec l cur gas:eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(YfLs s t ev rec l(n2w 83)_ _(YfMg false)(YfMh false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YfMv(set_locals FEMPTY(dec_clock(YaY s(n2w 83))))y ev rec l cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Theorem YfMz {F}(s t:state 64 F)ev rec cur gas:eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Sx Buf Arena L G G2 Al Roof Call;pose proof(proj1 Sx)as St;set(en:=YaY s(n2w 83))in*.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YUr s z ev rec).
{ intros z r Run Good;pose proof(YfMg false)as Route;pose proof(YfMh false)as Fn.
apply(YzY en z _ _ _(fun x=>YUr s x ev rec)r Route(Yxw _ _ Fn)eq_refl M(fun x y=>YfLu s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfMw s(set_locals FEMPTY(dec_clock(YaY s(n2w 83))))y ev rec cur gas o M Fr Gap Sx Buf Arena L G G2 Al Roof(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfLt)by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yjb)by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YiI z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiI u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
Import QUP QAt QfC QUg Qma QgC QeC QdU Qe0 Qbz.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX Qae Qad Qaq Qbl QaT QG QZ QU Qaa Qac Qaj Qhf QaA Qar QbY Qab Qau Qfw Qa8 Qdi Qbb Qat Q94.
  Theorem YfN0(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:eval a Yaq=Some(ValWord(n2w 83)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yae a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfMy a out ev rec l cur gas Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfMz a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(proj1(YfMk a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call)))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC5 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfi a ev rec Act)|exact(Yfi a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
apply(YUv a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YzP a ev rec hp x(Yfi a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfi a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YTM a ev rec base(w2n cap)hp(Yfi a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLj ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(YfMx a out ev rec x cur gas Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.
Theorem YfN1(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:eval a Yaq=Some(ValWord(n2w 83)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfMz a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfM3 a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfM4 a out bs tx msg fence first owns Ro); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yy)with scratchStart in Hi.
unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(proj1(YfMk a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call))).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(YfMx a out ev rec x cur gas Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
Import QN QT QU Qaa QZ Qao QQ QbE Qbu Qar Qcn Qa6 QaG Qgz Qub QbW Qbb Qa3 Q9i Qard QJ Qac Qcl Qbm QiF Qc2 QGa Qo7 Qq0 QaA QaU Qbn Qaj QTd QbCk QbDM QbCh Qq1.
  Lemma YfN2 {F}(en s t:state 64 F)ev cur gas q r:mapped en ->YH ev ->YF en ev ->Yl en ev 32=Word cur ->Yl en ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->reached wide_body en q s ->YfJ3 q=true ->YF s ev ->Yae s ev ->evaluate(q,s)=(r,t) ->YaZ r ->globals t=globals s/\YdV s t(w2n(Y8(memory s)ev 24))(w2n(Y8(memory s)ev 32)).
Proof.
intros M Fr Ev Len Gas GM Align Limit At Check Vs Buf Body Flow.
destruct(YfJL(fun _=>False)en s q ev cur gas M Fr Ev Len Gas(or_introl GM)Align Limit At Check)as(-> &len&off&L32&Off&Bound).
destruct Bound as[Bound|(_&_& [])].
pose proof(path_mapped _ _ _ _ M At)as My.
set(mem:=Y8(memory s)ev 24).
assert(B:Yl s ev 24=Word mem)by apply Ybt.
pose proof(Ye4 s ev 24 mem Vs(Ycn s ev 24 My Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[YgZ 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(YgZ 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(RunNormal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 7)YfJ2 ltac:(vm_compute;reflexivity)s t _(proj1 My)Body). }
destruct(YbM _ _ _ _ _ Body RunNormal)as(vs&p&ls&rt&rv&endStore&Args&Look&Emit& -> & ->).
assert(Sign:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",quad);(strlit "out",One)],(YdNT,One)))by(vm_compute;reflexivity).
assert(Values:exists v,vs=[v;ValWord(mem+off)%w]).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "value");Op asm.Add[YgZ 24;Var Local(strlit "s")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(Var Local(strlit "value")));try discriminate Args;injection Args as<-;eauto. }
destruct Values as(v& ->);unfold lookup_code in Look;rewrite(proj1 My),Sign in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Emit with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(AtOut:Ya entry YQS(mem+off)%w)by(unfold entry,YQS,Ya;cbn;reflexivity).
assert(LenW:Y8(memory s)ev 32=len)by(unfold Y8;unfold Yl in L32;rewrite L32;reflexivity).
pose proof Buf as(fp&Fp&Floor&Length&Cap).
rewrite LenW in Length.
assert(Sum:w2n(mem+off)%w=w2n mem+w2n off)by(rewrite<-(n2w_w2n off)at 1;apply Yo;pose proof(w2n_lt fp);unfold mem in*;lia).
assert(Fit:w2n(mem+off)%w+32<=dimword 64)by(rewrite Sum;pose proof(w2n_lt fp);unfold mem in*;lia).
destruct(YdNg entry endStore(mem+off)%w rv(proj1 My)AtOut Fit Emit)as(G&W).
split;[exact G|].
intros a A;rewrite LenW in A;apply W;rewrite Sum;unfold mem in*;lia.
Qed.
  Lemma YfN3 {F}(s t:state 64 F)ev rec origin cur gas(P:state 64 F->Prop)r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd -> (forall x y,Yx y=Yx x ->P x ->P y) -> (forall root site f args,YcP f=true ->YN site f args ->YcR root s P site f args) -> (forall x args p ls rt o u,mapped x ->P x ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yah o ->P u) -> (forall x y,globals y=globals x ->YdV x y(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaC x ev rec ->YaC y ev rec ->P x ->P y) ->P s ->YjC origin s ev rec ->evaluate(wide_body,s)=(r,t) ->YaZ r ->P t.
Proof.
intros M Fr Gap Ev L G G2 Al Roof Same HS HC HW Ps Bs E Flow.
set(Q:=fun x=>P x/\YjC origin x ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y D _ _(Px&Bx);exact(conj(Same x y D Px)(YDK origin x y ev rec D Bx))).
assert(Fund:YfMC true s cur gas)by(left;lia).
refine(proj1(YBB wide_body s Q T YfMI _ M YfJ3 _ wide_body ltac:(vm_compute;reflexivity)s r t(reached_root _ _)(conj Ps Bs)E Flow)).
- intros site f args H Here x p ls rt o y At(Px&Bx)Enter Run Fl.
split;[|exact(YfMK wide_body s origin ev rec site f args M Fr Gap H Here x p ls rt o y At Bx Enter Run Fl)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof H as H';apply Ym0 in H';destruct H' as[<-|[<-|[<-|[]]]].
+exact(HS wide_body site(strlit "stack_pop")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+exact(HS wide_body site(strlit "pc_add")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+exact(HC x args p ls rt o y Mx Px(proj1(proj2 Bx))(proj2(proj2 Bx))Enter Run Fl).
- intros q Mark x res y At(Px&Bx)Step Good.
pose proof Bx as(Bk&Buf&A).
pose proof(YfMU origin s ev rec cur gas M Fr Gap Ev L G Fund Al Roof q Mark x res y At Bx Step Good)as(By&_).
assert(GM:w2n gas<18446744073709551615)by lia.
destruct(YfN2 s x y ev cur gas q res M Fr Ev L G GM Al Roof At Mark(proj1(proj1(proj1 Bk)))Buf Step Good)as(Gl&W).
split;[exact(HW x y Gl W Buf(proj1 Bk)(proj1(proj1 By))Px)|exact By].
Qed.
Lemma YfN4 {F}(e y:state 64 F)ev rec a v cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->cellP e ev rec a v ->evaluate(wide_body,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfN3 e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YDD root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfMn x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMr x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Lemma YfN5 {F}(e y:state 64 F)ev rec l cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->placeP e ev rec l ->evaluate(wide_body,e)=(o,y) ->YaZ o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfN3 e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Y6k root e ev rec l M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfMo x u ev rec l args p ls rt o' Mx Fr Gap Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMs x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.
Lemma YfN6 {F}(origin e y:state 64 F)ev rec cur gas o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaC e ev rec ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->YUr origin e ev rec ->evaluate(wide_body,e)=(o,y) ->YaZ o ->YUr origin y ev rec.
Proof.
intros M Fr Gap Sx Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfN3 e y ev rec e cur gas _ o M Fr Gap(proj1(proj1 Live))L G G2 Al Roof(fun x z E=>YfLu origin x z ev rec E)_ _ _ Live(conj(conj Sx(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YfLx root e origin ev rec M Fr site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfMp origin x u ev rec args p ls rt o' Mx Fr Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx' Sz Px;exact(YfMt origin x z ev rec Gl W Bx Sx' Sz Px).
Qed.
Theorem YfN7 {F}(s t:state 64 F)ev rec a cur gas:eval s Yaq=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(YfLr s t ev rec(n2w 82)_ _ a(YfMg true)(YfMh true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YfN4(set_locals FEMPTY(dec_clock(YaY s(n2w 82))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Theorem YfN8 {F}(s t:state 64 F)ev rec l cur gas:eval s Yaq=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(YfLs s t ev rec l(n2w 82)_ _(YfMg true)(YfMh true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YfN5(set_locals FEMPTY(dec_clock(YaY s(n2w 82))))y ev rec l cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Theorem YfN9 {F}(s t:state 64 F)ev rec cur gas:eval s Yaq=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Sx Buf Arena L G G2 Al Roof Call;pose proof(proj1 Sx)as St;set(en:=YaY s(n2w 82))in*.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YUr s z ev rec).
{ intros z r Run Good;pose proof(YfMg true)as Route;pose proof(YfMh true)as Fn.
apply(YzY en z _ _ _(fun x=>YUr s x ev rec)r Route(Yxw _ _ Fn)eq_refl M(fun x y=>YfLu s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfN6 s(set_locals FEMPTY(dec_clock(YaY s(n2w 82))))y ev rec cur gas o M Fr Gap Sx Buf Arena L G G2 Al Roof(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfLt)by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yjb)by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YiI z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiI u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
Theorem YfNA(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:eval a Yaq=Some(ValWord(n2w 82)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yae a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfN8 a out ev rec l cur gas Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfN9 a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(proj1(YfMj true a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call)))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC5 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfi a ev rec Act)|exact(Yfi a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
apply(YUv a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YzP a ev rec hp x(Yfi a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfi a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YTM a ev rec base(w2n cap)hp(Yfi a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLj ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(YfN7 a out ev rec x cur gas Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.
Theorem YfNB(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:eval a Yaq=Some(ValWord(n2w 82)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfN9 a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfM3 a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfM4 a out bs tx msg fence first owns Ro); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yy)with scratchStart in Hi.
unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(proj1(YfMj true a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call))).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(YfN7 a out ev rec x cur gas Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qmp.
Module Q1V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qb9 QbA QaP Qao QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QmZ Qbs QQ ProtectedGlobal.
Import Qam Qe8 QlM QaU QZ Qao Qa6 Qc2 Qbm QdS.
Lemma YHH {F}(s t:state 64 F)f args p ls rt ev r:YdB Yd3Y f=true ->mapped s ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->forall i,YnG i ->Yl t ev i=Yl s ev i.
Proof.
intros Name M Ev Enter Run.
destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Yxj _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[24;32;40] ->Yl t ev i=Yl s ev i).
{ intros i In;assert(Away:forall j,List.In j Y8l ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply YdC in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YCY p en ev _ _ _(proj1 M)Ev(Yz6 _ _ Globals) (Yxj _ _ Calls)Check Away)as Safe.
exact(YhE p en _(proj1 M)Safe(p,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
intros i[->|[->| ->]];apply Keep;cbn;auto.
Qed.
Lemma Y6m {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->forall i,YnG i ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(Yl s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye4 s ev 16 sp Ev);[apply(Ycn s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(YFR s t ev sp rv Ev Read Run)as(Gl&_&Rest).
intros i I;unfold Yl;apply Rest;intro Eq;apply YdC in Eq;unfold YnG in I;change(dimword 64)with 18446744073709551616 in*;intuition lia.
- intros i _;unfold Yl;rewrite(f_equal fst(YQ0 s t tag ex(proj1 M)Run):memory t=memory s);reflexivity.
Qed.
End Q1V.
Module QhK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QdM QZ Qaa Qff Qak QbD Qaq QaU Qac QeU Qf6 QbK QaF Qaz Qap Qbn Qaj Qbb Qa6 QsB Qcn.
Import SourceSemantics.
Import QaZ FrameIterationWork.
Import Qdu Qff QE8 QdZ Qcn Qa6 QDC Qhw Qub QbW Qwi Qkt Qa3 Qbz QfN QPj Qgz QjT Qe0 Qbq QG QaR Qar Qa4 QRI Qwf Ql9 Qxf QgH Qzq QfD QuN QC7 QbD QNz QOA Qfs Qkj.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QdM QZ Qaa Qff Qak QbD Qaq QaU Qac QeU Qf6 QbK QaF Qaz Qap Qbn Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn ProtectedGlobal QbK.
Import Qa3.
Import Qao Qa6 QfD FrameIterationWork Qex.
Import QHJ.
Import Q8Y Qcl Qbu Qaa.
Import QNz Ql9 QbW Qgz Qdu.
Import QUP QbE Qar Qkj Qfs Qwi Qae5 QsB Qxf QE8.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qmh QGa QBj QN QT QU Qae5 Qaa QZ Qao QQ QbE Qbu Qar Qcn QbK Qa6 QaG Ql9 Qgz Qhw Qub QbW QdS Qbb Qa3 Qard QJ Qac Qcl.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qq0.
Local Opaque Yi guestAst evaluate dispatcher.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QG QT QN QQ QbK QZ QfG QaG QaH QJ QY Qa4 Qap Qaz QaR Qab Qak QU.
Import QaF Qff Qao Qaa Qac FrameIterationWork Qaj Qbd QeU.
Import Parameters.
Import Qcn Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Import Q0J QQ QbCU Qzn QbCY QiH QbE QbCX Qar Qbu Qq0 QaU QbD Qaq Q9c QBj QbCP QdS.
Import QbCe Qa2 ProtectedGlobal QbK.
Import Qgk QbCa QbCf QbD7 QarR QarS QarU Qae5 QQP QbCp Qo3.
Local Opaque Yi guestAst evaluate dispatcher.
Example output_nullary rev:exists c,Yge(n2w(YMP rev))dispatcher=Some(c,Some(Ykl(YfIs rev))).
Proof. destruct rev;vm_compute;eexists;reflexivity. Qed.
  Lemma Yqp {F}(u z:state 64 F)ev rec amount rv:mapped u ->YH ev ->w2n rec+104<=w2n ev ->YZ u ->Yae u ev ->YaC u ev rec ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->YaC z ev rec/\Yae z ev/\YZ z/\ (forall k,List.In k expansion_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals u)k) /\ (forall a,w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory z a=memory u a) /\ (forall a,w2n a+8<=scratchStart ->memory z a=memory u a).
Proof.
intros M Fr Gap Arena Buf Sx Arg Small Run.
pose proof Sx as(St&Bx&Rx).
pose proof St as(V&Cur&Empty& (b0&h0&cap&fp&top&_&_&_&_&_&_&_&Sp&Fp&_&Order&Before)).
pose proof Buf as(fp' &Fp' &Floor&Length&Cap);rewrite Fp in Fp';injection Fp' as<-.
pose proof Bx as(bb&cc&top' &Bb&Cc&T&Tr&Side);rewrite Sp in T;injection T as<-.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals u)k)by(intros k I;exact(YdFa u z k rv I(proj1 M)Run)).
assert(High:forall addr,w2n top<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z addr=memory u addr).
{ apply(YfL1 u z ev(Y8(memory u)ev 24)(Y8(memory u)ev 32)(Y8(memory u)ev 40)amount fp top _(proj1 M)V Arg(Ybt _ _ _)(Ybt _ _ _)(Ybt _ _ _)Fp Sp Cap Order Length Before ltac:(change scratchEnd with 2965299200;lia)Small Run). }
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory u addr).
{ destruct(classic(amount=n2w 0))as[Z|NZ].
- subst amount;intros addr _;pose proof(YfIk u z _ Arg Run)as Zf.
change(memory(Yj z)addr=memory(Yj u)addr);rewrite Zf;reflexivity.
- set(mem:=Y8(memory u)ev 24)in*;set(len:=Y8(memory u)ev 32)in*;set(cp:=Y8(memory u)ev 40)in*.
assert(Bm:Yl u ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;apply Ybt).
assert(Ln:Yl u ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybt).
assert(Cp:Yl u ev 40=Word(n2w(w2n cp)))by(rewrite n2w_w2n;apply Ybt).
assert(Sz':Ya u(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cp))as[Within|Grow].
+assert(Lim:w2n mem+w2n cp<=w2n ev)by lia.
exact(proj1(Ye22 u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)rv M Fr V Bm Ln Cp Sz' NZ' Floor Within Lim Run)).
+assert(Safe:w2n len+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(proj1(Ye25 u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)fp top rv M Fr V Arena Bm Ln Cp Sz' NZ' Fp Sp Order Before Floor Cap Grow Safe Run)). }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Field:forall q,q<=232 ->q<>32 ->q<>40 ->Yl z ev q=Yl u ev q).
{ intros q Q N1 N2;unfold Yl;apply High;[rewrite Off by lia;lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
assert(Rec:forall o,o<104 ->Yl z rec o=Yl u rec o).
{ intros o O;unfold Yl;assert(Ro:w2n(rec+n2w o)%w=w2n rec+o)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
apply High;[lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite Ro,Off in E by lia;lia. }
assert(Safe0:w2n(Y8(memory u)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[split;[|split]|split;[|split;[|split;[exact Keys|split;[intros a A N32 N40;apply High;[lia|exact N32|exact N40]|exact Low]]]]].
- exact(YfJZ u z ev rec amount rv M Fr Arena Buf Arg Safe0 St Run).
- exists bb,cc,top;rewrite !Field by lia;rewrite Keys by(vm_compute;tauto);auto.
- destruct Rx as(ev' &rec' &Ae&Cc' &Fe' &Lo' &Gp' &Tag).
unfold YF in V,Ae;rewrite V in Ae;injection Ae as<-;rewrite Cur in Cc';injection Cc' as<-.
exists ev,rec;unfold YF;rewrite !Keys by(vm_compute;tauto).
split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold Y8 in*;change(memory z(rec+n2w 48)%w)with(Yl z rec 48);change(memory z(rec+n2w 56)%w)with(Yl z rec 56).
rewrite !Rec by lia;exact Tw.
- exact(Ye2B u z ev amount rv fp top M Fr V Arena Fp Sp Order Before Buf Arg Small Run).
- exact(expansion_arenas u z rv M Arena Run).
Qed.
  Definition YSM:=[64;104;120;128;184].
Definition YfNC {F}(x y:state 64 F)(ev:word 64):=globals y=globals x/\ forall a,(forall i,List.In i YSM ->YmA(w2n ev+i)8 a) ->memory y a=memory x a.
Lemma YfND {F}(x y:state 64 F)ev q:YH ev ->YfNC x y ev ->q<=232 ->(forall i,List.In i YSM ->q+8<=i \/i+8<=q) ->Yl y ev q=Yl x ev q.
Proof.
intros Fr(G&W)Q Away;pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold Yl;apply W;intros i I;unfold YmA;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
destruct(Away i I);[left|right];lia.
Qed.
Lemma YfNE {F}(x y:state 64 F)ev a:YfNC x y ev ->w2n a+8<=w2n ev+64 ->memory y a=memory x a.
Proof. intros(G&W)A;apply W;intros i I;unfold YmA;cbn in I;repeat destruct I as[<-|I];try contradiction;left;lia. Qed.
Lemma YfNF q:List.In q[8;16;24;32;40;88;168;176;232] ->forall i,List.In i YSM ->q+8<=i \/i+8<=q.
Proof. intros Q i I;cbn in Q,I;repeat destruct Q as[<-|Q];try contradiction;repeat destruct I as[<-|I];try contradiction;lia. Qed.
Lemma YfNG {F}(x y:state 64 F)ev rec:YH ev ->YfNC x y ev ->Ya7 x ev rec ->Ya7 y ev rec.
Proof.
intros Fr K Stack;pose proof K as(G&_).
pose proof Stack as(Ev&Cur&Empty&base&height&cap&fp&top&B&H&C&Rest).
assert(Keep:forall j,j=8 \/j=16 \/j=232 \/j=168 \/j=176 ->Yl y ev j=Yl x ev j).
{ intros j J;apply(YfND x y ev j Fr K);[destruct J as[->|[->|[->|[->| ->]]]];lia|apply YfNF;cbn;destruct J as[->|[->|[->|[->| ->]]]];tauto]. }
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold empty_word in*;now rewrite G|]]].
exists base,height,cap,fp,top;rewrite !Keep by intuition;rewrite G;tauto.
Qed.
Lemma YfNH {F}(x y:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YfNC x y ev ->YaC x ev rec ->YaC y ev rec.
Proof.
intros Fr Gap K(St&Bx&Rx);pose proof K as(G&W).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Rec:forall o,o<104 ->Yl y rec o=Yl x rec o).
{ intros o O;unfold Yl;apply(YfNE x y ev _ K);rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(YfNG x y ev rec Fr K St)|split].
- destruct Bx as(bb&cc&top&Bb&Cc&T&Tr&Side);exists bb,cc,top.
rewrite(YfND x y ev 8 Fr K ltac:(lia)(YfNF 8 ltac:(cbn;tauto))),(YfND x y ev 232 Fr K ltac:(lia)(YfNF 232 ltac:(cbn;tauto))),G;auto.
- destruct Rx as(ev' &rec' &Ae&Cc' &Fe' &Lo' &Gp' &Tag);exists ev',rec'.
pose proof St as(V&Cur&_).
unfold YF in V,Ae|-*;rewrite V in Ae;injection Ae as<-;rewrite Cur in Cc';injection Cc' as<-.
rewrite G;split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold Y8 in*;change(memory y(rec+n2w 48)%w)with(Yl y rec 48);change(memory y(rec+n2w 56)%w)with(Yl y rec 56).
rewrite !Rec by lia;exact Tw.
Qed.
Lemma YfNI {F}(x y:state 64 F)ev:YH ev ->YfNC x y ev ->Yae x ev ->Yae y ev.
Proof.
intros Fr K Buf;pose proof K as(G&_).
apply(Yjs x y ev);[rewrite G;reflexivity| |exact Buf].
intros i I;unfold YnG in I;apply(YfND x y ev i Fr K);[destruct I as[->|[->| ->]];lia|apply YfNF;cbn;destruct I as[->|[->| ->]];tauto].
Qed.
Lemma YfNJ {F}(x y:state 64 F)ev:YfNC x y ev ->YZ x ->YZ y.
Proof. intros(G&_)A;exact(YbJz x y(eq_sym G)A). Qed.
Lemma YfNK {F}(x y:state 64 F)ev rec a v:YH ev ->w2n rec+104<=w2n ev ->(forall i,List.In i YSM ->YmA(w2n ev+i)8 a) ->YfNC x y ev ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Fr Gap Out K(W&Ba&Old);pose proof K as(G&Wk).
split;[exact(YfNH x y ev rec Fr Gap K W)|split;[|rewrite(Wk a Out);exact Old]].
intros b0 c0 B0 C0;rewrite(YfND x y ev 8 Fr K ltac:(lia)(YfNF 8 ltac:(cbn;tauto)))in B0.
rewrite(YfND x y ev 232 Fr K ltac:(lia)(YfNF 232 ltac:(cbn;tauto)))in C0;exact(Ba b0 c0 B0 C0).
Qed.
Lemma YfNL {F}(x y:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->YfNC x y ev ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Fr Gap K(W&Pl&L88).
split;[exact(YfNH x y ev rec Fr Gap K W)|split].
- intros b0 c0 B0 C0;rewrite(YfND x y ev 8 Fr K ltac:(lia)(YfNF 8 ltac:(cbn;tauto)))in B0.
rewrite(YfND x y ev 232 Fr K ltac:(lia)(YfNF 232 ltac:(cbn;tauto)))in C0;exact(Pl b0 c0 B0 C0).
- rewrite(YfND x y ev 88 Fr K ltac:(lia)(YfNF 88 ltac:(cbn;tauto)));exact L88.
Qed.
Lemma YfNM {F}(origin x y:state 64 F)ev rec:YH ev ->YfNC x y ev ->YUr origin x ev rec ->YUr origin y ev rec.
Proof.
intros Fr K(St&Kx&Wx);pose proof K as(G&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf.
split;[exact(YfNG x y ev rec Fr K St)|split;[intros k I;rewrite G;exact(Kx k I)|]].
intros a A;rewrite(YfNE x y ev a K ltac:(lia));exact(Wx a A).
Qed.
Import Qzn Q1V QGa.
Definition YfNN f:=bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "extend_memory").
Example out_bnd_checked rev:Yjp YfIo(effect_function YfNN 5)(output_body rev)=true.
Proof. destruct rev;vm_compute;reflexivity. Qed.
Lemma YfNO {F}(s t:state 64 F)f args p ls rt r: (f=strlit "stack_pop" \/f=strlit "charge_gas") ->mapped s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->forall key,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name M(vs&_&L&_)E key In;rewrite(proj1 M)in L.
refine(YbK key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->| ->];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
  Lemma YfNP {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcR(output_body rev)e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,YfNC x z ev ->P x ->P z) ->P e ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDK e x z ev rec D Bx))).
assert(ObsOut:forall a,YOJ ev rec a ->forall i,List.In i YSM ->YmA(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold YmA;cbn in I.
- left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfNC x z ev ->Q x ->Q z).
{ intros x z K(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(YfNH x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfNI x z ev Fr K Bf)|exact(YfNJ x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine(proj1(YBB(output_body rev)e Q T _(Yp0 _ _ Q T YfNN _ M 5)M YfIo _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNN in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfNO x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfNO x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO8 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRh _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkF 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfIr _ Mark)as(i&Off& ->).
destruct(YfJ0 e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YSM)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.
  Theorem YfNQ input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64)f body a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) -> (forall o y,reached QG.entry_call start body(set_locals FEMPTY(dec_clock(YaY s op))) ->evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaZ o ->cellP y ev rec a(memory s a)) ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ye9 ev rec a ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=YaY s op).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzY en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Inside Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Theorem YfNR input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l(op:word 64)f body:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,Yge op dispatcher=Some(cost,Some(Ykl f))) ->FLOOKUP Yi f=Some([],(body,One)) -> (forall o y,reached QG.entry_call start body(set_locals FEMPTY(dec_clock(YaY s op))) ->evaluate(body,set_locals FEMPTY(dec_clock(YaY s op)))=(o,y) ->YaZ o ->placeP y ev rec l) ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=YaY s op).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzY en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Inside Body);destruct o;exact Flow||contradiction. }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Lemma YfNS {F}(start e y:state 64 F)(rev:bool)ev rec a v o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w -> (forall i,List.In i YSM ->YmA(w2n ev+i)8 a) ->Yae e ev ->YZ e ->cellP e ev rec a v ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Run Flow.
refine(YfNP start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YDD _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z K Px;exact(YfNK x z ev rec a v Fr Gap Out K Px).
Qed.
Lemma YfNT {F}(start e y:state 64 F)(rev:bool)ev rec l o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->placeP e ev rec l ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Live Run Flow.
refine(YfNP start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y6k _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros x z K Px;exact(YfNL x z ev rec l Fr Gap K Px).
Qed.
Lemma YfNU {F}(start origin e y:state 64 F)(rev:bool)ev rec o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaC e ev rec ->Yae e ev ->YZ e ->YUr origin e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->YUr origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Live Run Flow.
refine(YfNP start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>YfLu origin x z ev rec E)_ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfLx _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfLw k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros x z K Px;exact(YfNM origin x z ev rec Fr K Px).
Qed.
Theorem YfNV input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w(YMP rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->(forall i,List.In i YSM ->YmA(w2n ev+i)8 a) ->Yae s ev ->YZ s ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Out Buf Arena Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNQ input ctxt s0 k s t ev rec(n2w(YMP rev))(YfIs rev)(output_body rev)a D(output_nullary rev)(output_code rev)); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfNS start _ y rev ev rec a(memory s a)o Cs Inside M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Body Flow).
Qed.
Theorem YfNW input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w(YMP rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->YZ s ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNR input ctxt s0 k s t ev rec l(n2w(YMP rev))(YfIs rev)(output_body rev)D(output_nullary rev)(output_code rev)); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfNT start _ y rev ev rec l o Cs Inside M Fr Gap Buf Arena Live Body Flow).
Qed.
Theorem YfNX input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w(YMP rev))) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Call;pose proof(proj1 Sx)as St;set(en:=YaY s(n2w(YMP rev)))in*.
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YUr s z ev rec).
{ intros z r Run Good;destruct(output_nullary rev)as(cost&R);pose proof(output_code rev)as Fn.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(YfIs rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzY en z _ _ _(fun x=>YUr s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YfLu s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfNU start s(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfLt)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yjb)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YiI z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiI u t ev rec(f_equal(@Yx HostMemory.HostMemory)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
  Lemma YfNY {F}(start origin e y:state 64 F)(rev:bool)ev rec o:panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->YdO origin e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaZ o ->YdO origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YfNP start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>Ysj origin x z ev rec E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YkU _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x z K(Sx&Ob);split;[exact(YfNH x z ev rec Fr Gap K Sx)|].
intros a A;rewrite(proj2 K a).
+exact(Ob a A).
+intros i I;unfold YmA;cbn in I;destruct A as([(off&L& ->)|Hi] &_).
*left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
*right;repeat destruct I as[<-|I];try contradiction;lia.
Qed.
Theorem YfNZ input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w(YMP rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;set(en:=YaY s(n2w(YMP rev))).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y7U s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost&R);pose proof(output_code rev)as Fn.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(YfIs rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzY en z _ _ _(fun x=>YdO s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ysj s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfNY start s(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Buf Arena(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.
Import Qzq QUP QAt QfC QUg Qma QgC QeC QdU Qe0 Qbz.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QY QaX Qae Qad Qaq Qbl QaT QG QZ QU Qaa Qac Qak Qaj Qhf Qar QbY Qab Qau Qfw Qa8 Qbb Qat Qdi Qmh Q94.
Import SourceSemantics.
  Theorem YfNa input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(rev:bool)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w(YMP rev))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yae a ev ->YZ a ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfNW input ctxt s0 k a out rev ev rec l D Root Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfNX input ctxt s0 k a out rev ev rec D Root Fetch M Fe Low Gap Sx Buf Arena Call)as(_&Keys&Wint).
pose proof(proj2(YfNZ input ctxt s0 k a out rev ev rec D Root Fetch M Fe Gap Sx Buf Arena Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC5 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfi a ev rec Act)|exact(Yfi a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
apply(YUv a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YzP a ev rec hp x(Yfi a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfi a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YTM a ev rec base(w2n cap)hp(Yfi a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLj ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YSM ->YmA(w2n ev+i)8 x).
{ intros i I;unfold YmA;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfNV input ctxt s0 k a out rev ev rec x D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.
Theorem YfNb input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(rev:bool)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w(YMP rev))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Call C.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfNX input ctxt s0 k a out rev ev rec D Root Fetch M Fe Low Gap Sx Buf Arena Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfM3 a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfM4 a out bs tx msg fence first owns Ro); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yy)with scratchStart in Hi.
unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YfNZ input ctxt s0 k a out rev ev rec D Root Fetch M Fe Gap Sx Buf Arena Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YSM ->YmA(w2n ev+i)8 x).
{ intros i I;unfold YmA;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfNV input ctxt s0 k a out rev ev rec x D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out Buf Arena(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End QhK.
Module QbDO.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ QgV Qb7 QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao FrameIterationWork Qaj.
Import Parameters.
Import QdD Qbq Qaq Qav QaX Qcu Qeg.
Import SourceSemantics.
Import Qb7.
Local Opaque guestAst.
Import Q0J QQ QbCP QbCU QbCY QbE QbCX Qbu Qgk.
Import HostMemory.
Import QbD Qaq QbCe.
Import lemmas.
Import Qo7 QbCk Qi7 Qard Qbu Qem.
Import QeL SiteTracker Qlo.
Definition YOT:=Yh guestFn_op_returndatacopy.
Definition YfNc(p:prog 64):=match p with|panLang.Call(Some(None,None))f(Op asm.Add[_;Var Local v]::_)=>bool_decide(f=strlit "memcpy") &&bool_decide(v=strlit "ms") |_=>false end.
Lemma YfNd p:YfNc p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold YfNc;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite andb_true_iff;intros(E&_);apply bool_decide_spec in E;subst;eauto. Qed.
Definition YfNe:=Eval vm_compute in grow_preparation 16(source_callees YOT).
Definition YfNf:=Qb9.YdB YfNe.
Example rdc_scope:forallb(YaF YfNc YfNf)(functions guestAst)=true/\ forallb(YaF(fun _=>false)YfNf)(functions guestAst)=true/\excludes_site(fun _=>false)YfNf YOT=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rdc_lookup:FLOOKUP Yi(strlit "op_returndatacopy")=Some([],(YOT,One)).
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Yg7 start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qau.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yae x ev.
Let transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=YfIx ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,YfIw g=true ->YN st g argv ->YcR Yz s P st g argv:= @YfIz input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Y8(memory s)ev 64)<=200000000.
Hypothesis Aligned:YdK s ev.
End Dispatch.
End QbDO.
Module QbDP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qao QbCg QU QdD QuE QbE Qbu.
Import list.
Import alist.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YfNg {F}(u t:state 64 F)args b ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a z:code u=Yi ->YH ev ->entry_call u(strlit "buffer_read")args b ls rt -> (forall vs o sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->w2n(Y8(memory u)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32)) ->YgF u ev rec bs pl rows n bo arr tx log builder msg fence first a z ->Yae u ev ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->YgF t ev rec bs pl rows n bo arr tx log builder msg fence first a z/\Yae t ev.
Proof.
intros Cu Fr En Ok Live Buf Run.
assert(Db:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)], (Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_|- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_|- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v|- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
destruct(Ok _ _ _ Av eq_refl eq_refl)as(From&To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp&_&Floor&Len&Cap).
eapply(YfJ1 inner t ev rec bs pl rows n bo arr tx log builder msg fence first a z _ _ Fr From To).
- apply(YbVm inner t w w0 w2 w1 rv);[exact Cu| | | | | | |exact Run];try(unfold inner,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- exact(Yhl u inner ev rec bs pl rows n bo arr tx log builder msg fence first a z eq_refl Live).
- exact Buf.
Qed.
End QbDP.
Module QbDQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ.
Import Quw PlacedSites RunInvCont SiteEm QiH.
Import QbCl QbE Qcl Qbu QQP QeL Qey QvZ Qvp Qwj QrP Qq6 QvJ Qam QjF Qh0 Qi7 QuY Qj4 Qft Qc2 Qbm Qow Qa6 SiteTracker Qaq.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YfNh {F}(e u:state 64 F)q args bs(ev cur gas:word 64):mapped e ->YH ev ->YF e ev ->Yl e ev 32=panSem.Word cur ->Yl e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->lreach(Yh guestFn_copy_from_buffer)e q u ->YN q(strlit "buffer_read")args ->Yae u ev ->forall vs dst sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 4=Some(ValWord dst) ->nth_error vs 3=Some(ValWord sz) ->w2n(Y8(memory u)ev 24)<=w2n dst/\w2n dst+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit Lb R Here Buf.
destruct(Yl e ev 16)as[sp0]eqn:S16;destruct(Yl e ev 24)as[mem]eqn:M24;destruct(Yl e ev 40)as[cap]eqn:M40.
destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold Yh in R;cbn[guestFn_copy_from_buffer body]in R.
  destruct(Yl9 _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YFP v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
  destruct(Yl9 _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "dstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2&S2&G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
  destruct(Yl9 _ _ _ _ _ _ _ _ R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3&S3&G3).
destruct(YFP v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite Yks by discriminate;unfold s2;rewrite Yks by discriminate;unfold s1;exact(YqD _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(YqD _ _ _ _)).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yht)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yht);(strlit "size",Yht)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
  destruct(Yl9 _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(Yoy s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yht)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(Yjv h i j k))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHT _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
  destruct(Yl9 _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !Yks by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !Yks by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(Yhy h i j k)))by(unfold s5;rewrite Yks by discriminate;unfold s4;exact(YqD _ _ _ _)).
  destruct(Yl9 _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6&Mz6).
destruct(Yoy s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply YdFl in Q6;[|exact(proj1 W5)];destruct Q6 as(fee&dl& -> &Bd).
assert(Cov:fee<>YjW ->Yhy h i j k=n2w 0 \/w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5&M5&G5&C24&C32&C40).
refine(YdHW _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6); [unfold YF;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
  assert(Gas6:Yl s6 ev 64=panSem.Word gas).
{ unfold Yl,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite Yks by discriminate;unfold s5;exact(YqD _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(YqD _ _ _ _)).
  destruct(Yl9 _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
assert(Lb6:FLOOKUP(locals s6)(strlit "base")=Some(ValWord bs))by(unfold s6,s5,s4,s3,s2,s1;rewrite !Yks by discriminate;exact Lb).
pose proof A7 as A7o;cbn[extra.OPT_MMAP eval]in A7;rewrite Lb6,Lw6,Lx6 in A7;cbn in A7.
destruct(Yoy s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7o)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yl s7 ev 64=panSem.Word gas)by(unfold Yl,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
  destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(Yoy s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite YqD;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Ybb(strlit "ev")64)=Some(ValWord gas)).
{ apply(Ye4 gen ev 64 gas EvG);[exact(Ycn gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(YX2 gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>YjW).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord YjW))as[Eq|NE].
- injection Eq as ->;change(w2n YjW)with 18446744073709551615 in Debit;lia.
- destruct(Y8w aen z7 xa YjW(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n YjW)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YI6 gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YI _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yl,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite Yks by discriminate;exact Lx6).
  destruct(lreach_seq _ _ _ _ _ R8)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(Yoy s8 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W8)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx8;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(Ydc,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W8 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yl z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite<-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YF;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Te:YF z12 ev).
{ unfold YF;rewrite(YdFa een z12(strlit "ev")v12 ltac:(cbn;auto 12)C10 Eb12),Ge;exact Ev. }
set(s12:=set_locals(locals s8)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(Yhy h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !Yks by discriminate;unfold s6,s5;rewrite !Yks by discriminate;unfold s4;exact(YqD _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !Yks by discriminate;unfold s6;rewrite Yks by discriminate;exact Lm5. }
  destruct(lreach_seq _ _ _ _ _ R12)as[(-> &_)|[Rl|(w13&E13&R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> &_)|[Rl|(w14&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YJp in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdMx _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJp in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(Yl9 _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&R14)];[notsite Here|].
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(Yoy s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yht)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(Yjv a b c d))by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdHT _ z14 a b c d v14 FLm E14)as ->.
destruct(YAn s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14&Gz14).
set(s14:=set_var(strlit "ms")_ _)in R14.
assert(C14:code s14=Yi)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C12).
destruct(Yl9 _ _ _ _ _ _ _ _ R14)as[(-> &_)|(b15&ls15&rt15&v15&z15&En15&E15&Sh15&R15)];[notsite Here|].
destruct(YAn s14 z15(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En15 E15)as(Mz15&Gz15).
apply YFA in R15;destruct R15 as(-> & ->).
set(u:=set_var(strlit "ds")v15(set_locals(locals s14)z15)).
assert(NZ:Yhy h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
set(mem_now:=Y8(memory u)ev 24).
assert(U24:Yl u ev 24=panSem.Word mem_now)by apply Ybt.
assert(U32:Yl u ev 32=panSem.Word(cur+dl)%w)by(unfold Yl,u;cbn[memory set_var set_locals];rewrite Mz15;unfold s14;cbn[memory set_var set_locals];rewrite Mz14;unfold s12;cbn[memory set_locals];exact T32).
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(unfold u;cbn[globals set_var set_locals];rewrite Gz15;unfold s14;cbn[globals set_var set_locals];rewrite Gz14;unfold s12;cbn[globals set_locals];exact Te).
assert(Lnu:FLOOKUP(locals u)(strlit "n")=Some(ValWord(Yhy h i j k)))by(unfold u;rewrite Yks by discriminate;unfold s14;rewrite Yks by discriminate;exact Ln12).
assert(Lmu:FLOOKUP(locals u)(strlit "ms")=Some(ValWord(Yhy a b c d)))by(unfold u;rewrite Yks by discriminate;unfold s14;exact(YqD _ _ _ _)).
assert(Cu:code u=Yi)by(unfold u;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E15);exact C14).
change(w2n cur<=2965299200)in Limit.
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[YN]in Here;destruct Here as[_ Ea];subst args.
intros vs o sz Av N4 N3.
destruct(mmap_nth _ _ _ 3 _ Av eq_refl)as(y3&Y3&Ea3);rewrite N3 in Y3;injection Y3 as<-.
destruct(mmap_nth _ _ _ 4 _ Av eq_refl)as(y4&Y4&Ea4);rewrite N4 in Y4;injection Y4 as<-.
cbn[eval]in Ea3;rewrite Lnu in Ea3;injection Ea3 as<-.
destruct(YJH _ _ _ _ Ea4)as(aa1&bb1&L1&B1&Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem_now Evu L1 U24)as Ha1;injection Ha1 as ->.
cbn[eval]in B1;rewrite Lmu in B1;injection B1 as<-.
assert(End:Y8(memory u)ev 32=(cur+dl)%w)by(unfold Y8;unfold Yl in U32;rewrite U32;reflexivity).
change(Yae u ev)in Buf;destruct Buf as(ptr&Ptr&BaseLow&Length&Fit);rewrite End,Lw in Length.
assert(Sum:w2n(mem_now+Yhy a b c d)%w=w2n mem_now+w2n(Yhy a b c d)).
{ apply wadd;unfold mem_now;pose proof(w2n_lt ptr);lia. }
rewrite End,Lw;fold mem_now;rewrite Sum;lia.
Qed.
End QbDQ.
Module QbDR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import QTJ.
Definition copy_leaf(src len:exp 64):prog 64:=Seq(panLang.Call(Some(None,None))(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len])(panLang.Return(panLang.Const(n2w 0))).
Example copy_lookup:FLOOKUP Yi(strlit "copy_from_buffer")=Some([(strlit "base",One);(strlit "buf",One);(strlit "buf_len",One)],(YH8,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfNi {F}(s t:state 64 F)src len r(P:state 64 F->Prop): (forall x y,Yj y=Yj x ->P x ->P y) ->code s=Yi -> (forall ls z o,entry_call s(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len]YH8 ls One ->Ya(set_locals ls(dec_clock s))(strlit "base")(n2w 3) ->evaluate(YH8,set_locals ls(dec_clock s))=(o,z) ->Yah o ->P z) ->evaluate(copy_leaf src len,s)=(r,t) ->Yah r ->P t.
Proof.
intros Frame C Body Run Flow;unfold copy_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
remember[panLang.Const(n2w 3);src;len]as args.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|injection Run as<- <-;contradiction].
assert(Vals:exists x y,vs=[ValWord(n2w 3);x;y]).
{ subst args;cbn[extra.OPT_MMAP eval]in A;destruct(eval s src), (eval s len);try discriminate A;injection A as<-;eauto. }
destruct Vals as(x&y& ->).
unfold lookup_code in Run;rewrite C,copy_lookup in Run.
destruct(_&&_)%bool eqn:Ok in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(YH8,set_locals ?ls(dec_clock s))]=>set(l:=ls)in*end.
assert(En:entry_call s(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len]YH8 l One).
{ exists[ValWord(n2w 3);x;y];split;[now subst args|split;[unfold lookup_code;rewrite C,copy_lookup,Ok;reflexivity|exact Tick]]. }
subst args.
assert(Base:Ya(set_locals l(dec_clock s))(strlit "base")(n2w 3))by reflexivity.
destruct(evaluate(YH8,set_locals l(dec_clock s)))as[[o|]u]eqn:Inner;[|injection Run as<- <-;contradiction].
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body l u _ En Base Inner Logic.I)].
- injection Run as<- <-;eapply(Frame u);[reflexivity|exact(Body l u _ En Base Inner Flow)].
Qed.
End QbDR.
Module QbDS.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ QgV Qb7 QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao FrameIterationWork Qaj.
Import Parameters.
Import QdD Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Import Qb7.
Local Opaque guestAst.
Import Q0J QQ QbCP QbCU QbCY QbE QbCX Qbu Qgk.
Import HostMemory.
Import QbD Qaq QbCe.
Import lemmas.
Import Qo7 QbCk Qi7 Qard Qbu Qem.
Import SiteTracker.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Yg7 start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qau.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yae x ev.
Let transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=YfIx ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,YfIw g=true ->YN st g argv ->YcR Yz s P st g argv:= @YfIz input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Y8(memory s)ev 64)<=200000000.
Hypothesis Aligned:YdK s ev.
End Dispatch.
End QbDS.
Module QV5.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ QgV Qb7 QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qao FrameIterationWork Qaj.
Import Parameters.
Import QdD Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Import Qb7.
Local Opaque guestAst.
Import Q0J QQ QbCP QbCU QbCY QbE QbCX Qbu Qgk.
Import HostMemory.
Import QbD Qaq QbCe.
Import lemmas.
Import Qo7 QbCk Qi7 QaZ QiF Qard Qbu Qem QbDS.
Definition copy_code(data:bool):word 64:=if data then n2w 55 else n2w 57.
Definition copy_name(data:bool):=if data then strlit "op_calldatacopy" else strlit "op_codecopy".
Definition YfNj(data:bool):=Yh(if data then guestFn_op_calldatacopy else guestFn_op_codecopy).
Definition YfNk(base:exp 64)(off:N):exp 64:=panLang.Load One(Op asm.Add[base;panLang.Const(n2w off)]).
Definition YfNl(data:bool):=if data then YfNk(Var Local(strlit "msg"))88 else YgZ 48.
Definition copy_length(data:bool):=if data then YfNk(Var Local(strlit "msg"))96 else YgZ 56.
Example copy_lookup_handler data:FLOOKUP Yi(copy_name data)=Some([],(YfNj data,One)).
Proof. destruct data;vm_compute;reflexivity. Qed.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:Yg7 start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start Yz s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qas.builder_region.
Variables a b:Qau.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>YgF x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yae x ev.
Let transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=YfIx ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,YfIw g=true ->YN st g argv ->YcR Yz s P st g argv:= @YfIz input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Y8(memory s)ev 64)<=200000000.
Hypothesis Aligned:YdK s ev.
End Dispatch.
End QV5.
Module Ql8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QdM QZ Qaa Qff Qak QbD Qaq QaU Qac Qaf QeU Qf6 QbK QaF Qaz Qap Qbn Qaj QuE Qbb Qa6 QsB Qcn.
Import SourceSemantics.
Import QaZ FrameIterationWork.
Import Qdu Qff QE8 QdZ Qcn Qa6 QDC Qub QbW Qwi Qkt Qa3 Qbz QfN QPj Qgz QjT Qe0 Qbq QG Qaf QaR Qar Qa4 QRI Qwf QNn Ql9 Qxf QgH Qzq QfD QuN QC7 QbD QNz QOA Qfs Qkj.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad QY.
Import QdM QZ Qaa Qff Qak QbD Qaq QaU Qac Qaf QeU Qf6 QbK QaF Qaz Qap Qbn Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcn ProtectedGlobal QbK.
Import Qa3.
Import Qao Qa6 QfD FrameIterationWork Qex.
Import QHJ.
Import Q8Y Qbu Qaa.
Import QNz Ql9 QbW Qgz Qdu.
Import QUP QbE Qar Qkj Qfs Qwi QsB Qxf QE8.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qmh QGa QBj QN QT QU Qaa QZ Qao QQ QbE Qbu Qar Qcn QbK Qa6 QaG Ql9 Qgz Qub QbW QdS Qbb Qa3 Qard QJ Qaf Qac QiF.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import Qq0.
Local Opaque Yi guestAst evaluate dispatcher.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QG QT QN QQ QbK QZ QfG QaG QaH QJ Qaf QY Qa4 Qap Qaz QaR Qab QaA Qak QU.
Import QaF Qff Qao Qaa Qac FrameIterationWork Qaj Qbd QeU.
Import Parameters.
Import Qcn Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Import Q0J QQ QbCU Qzn QbCY QiH QbE QbCX Qar Qbu Qgk Qq0 QaU QbD Qaq Q9c QBj Qo3 QbCP QdS.
Import QbCe Qa2 ProtectedGlobal QbK.
Import Parameters.
Import QT QN QJ Qao Qaa QU Qec Qrl QuE QbE QaG QQ Qbu.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ Qpg.
Import QG QT QN QQ QbK QZ QfG QaG QaH QJ Qaf QY Qa4 Qap Qaz QaR Qab QaA Qak QU.
Import QaF Qff Qao Qaa Qac FrameIterationWork Qaj Qbd QeU.
Import Parameters.
Import Qcn Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Import Q0J QQ QbCP QbCU Qzn QbCY QiH QbE QbCX Qar Qgk Qq0 QaU QbD Qaq QgH QbCe QBj QdS Qo7 QbCk Qi7 QaZ QuN QiF QfD QHJ QNn QC7 Qard Qbu Qem.
Import QeL SiteTracker.
Import QhK Qmp Qrl Qec QbDO QbCm QTJ.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YfNm {F}(u t:state 64 F)args b ls rt rv ev:panSem.code u=Yi ->entry_call u(strlit "memcpy")args b ls rt -> (forall o src sz,extra.OPT_MMAP(eval u)args=Some[ValWord o;ValWord src;ValWord sz] ->w2n(Y8(memory u)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32)) ->Yae u ev ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->globals t=globals u/\YdV u t(w2n(Y8(memory u)ev 24))(w2n(Y8(memory u)ev 32)).
Proof.
intros Cu En Ok Buf Run.
assert(Db:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)], (Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_|- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_|- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v|- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
destruct(Ok _ _ _ Av)as(From&To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp&_&Floor&Len&Cap).
assert(W:YdV inner t(w2n w1)(w2n w)).
{ apply(YX7 inner t w1(w2n w)rv);[reflexivity|now rewrite n2w_w2n| | |exact Run];pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia. }
split;[exact(YOF inner t _ Cu Run)|intros a A;apply W;lia].
Qed.
  Lemma Y71 {F}(origin x y:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals y=globals x ->(forall a,w2n rec<=w2n a ->memory y a=memory x a) ->YjC origin x ev rec ->YjC origin y ev rec.
Proof.
intros Fr Gap G Up(((St&Bx&Rx) &Ob) &Buf&A).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Field:forall q,q<=232 ->Yl y ev q=Yl x ev q)by(intros q Q;unfold Yl;apply Up;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Rec:forall o,o<104 ->Yl y rec o=Yl x rec o)by(intros o O;unfold Yl;apply Up;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[split;[split;[|split]|]|split].
- pose proof St as(Ev&Cur&Empty&base&height&cap&fp&top&B&H&C&Rest).
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold empty_word in*;now rewrite G|]]].
exists base,height,cap,fp,top;rewrite !Field by lia;rewrite G;tauto.
- destruct Bx as(bb&cc&top&Bb&Cc&T&Tr&Side);exists bb,cc,top;rewrite !Field by lia;rewrite G;auto.
- destruct Rx as(ev' &rec' &Ae&Cc' &Fe' &Lo' &Gp' &Tag).
pose proof St as(V&Cur&_).
unfold YF in V,Ae;rewrite V in Ae;injection Ae as<-;rewrite Cur in Cc';injection Cc' as<-.
exists ev,rec;unfold YF;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold Y8 in*;change(memory y(rec+n2w 48)%w)with(Yl y rec 48);change(memory y(rec+n2w 56)%w)with(Yl y rec 56).
rewrite !Rec by lia;exact Tw.
- intros a([(off&L& ->)|Hi] &N);rewrite Up;[exact(Ob _(conj(or_introl(ex_intro _ off(conj L eq_refl)))N))| |exact(Ob a(conj(or_intror Hi)N))|lia].
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply(Yjs x y ev);[rewrite G;reflexivity| |exact Buf].
intros i I;apply Field;unfold YnG in I;lia.
- exact(YbJz x y(eq_sym G)A).
Qed.
Import Qzn Q1V QGa Qo3.
Definition YX8 f:=bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "pc_add") ||bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "extend_memory").
Example rdc_copy_checked:Yjp YfNc(effect_function YX8 5)YOT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_keys {F}(s t:state 64 F)f args p ls rt r: (f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->mapped s ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->forall key,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name M(vs&_&L&_)E key In;rewrite(proj1 M)in L.
refine(YbK key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->|[->| ->]];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
  Lemma YfNn {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:Yjp mark(effect_function YX8 5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcR body e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->YjC e x ev rec ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall x z,globals z=globals x ->YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaC x ev rec ->YaC z ev rec ->P x ->P z) ->P e ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDK e x z ev rec D Bx))).
refine(proj1(YBB body e Q T _(Yp0 _ _ Q T YX8 _ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YX8 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO8 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRh _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkF 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:YjC e z ev rec)by(apply(Y71 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
  Lemma YfNo {F}(e:state 64 F)ev cur gas:mapped e ->YH ev ->YF e ev ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->forall q,YfNc q=true ->forall x r z,reached YOT e q x ->Yae x ev ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)).
Proof.
intros Mx Fr Ev Len Gas FundsU Align Limit q Check y r fin Y Buf Body Flow.
destruct rdc_scope as(Scope&Closed&Root).
pose proof(YNU _ _ _ _ _ _ Scope Closed Root(proj1 Mx)Y Check)as Lex.
destruct(YfNd q Check)as(args& ->).
pose proof(YfJS e y(panLang.Call(Some(None,None))(strlit "memcpy")args)args ev cur gas Mx Fr Ev Len Gas FundsU Align Limit Lex(conj eq_refl eq_refl)Buf)as Span.
pose proof(YJ _ _(proj1 Mx)_ _ Y)as Cy.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 6)(panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)y fin _ Cy Body). }
destruct(YbM _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(p&ls&rt&rv&out&En&Copy& ->).
destruct(YfNm y out args p ls rt rv ev Cy En Span Buf Copy)as(G&W).
exact(conj G W).
Qed.
Example rdc_nullary:exists c,Yge(n2w 62)dispatcher=Some(c,Some(Ykl(strlit "op_returndatacopy"))).
Proof. vm_compute;eexists;reflexivity. Qed.
Lemma YfNp {F}(start e y:state 64 F)ev rec a v cur gas o:panSem.code start=Yi ->reached QG.entry_call start YOT e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP e ev rec a v ->evaluate(YOT,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YfNn start e y YOT YfNc ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YDD _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros q Mark x r z At Bx Body Fl;exact(YfNo e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMr x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Lemma YfNq {F}(start e y:state 64 F)ev rec l cur gas o:panSem.code start=Yi ->reached QG.entry_call start YOT e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->placeP e ev rec l ->evaluate(YOT,e)=(o,y) ->YaZ o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YfNn start e y YOT YfNc ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y6k _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros q Mark x r z At Bx Body Fl;exact(YfNo e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMs x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.
Lemma YfNr {F}(start origin e y:state 64 F)ev rec cur gas o:panSem.code start=Yi ->reached QG.entry_call start YOT e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaC e ev rec ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->YUr origin e ev rec ->evaluate(YOT,e)=(o,y) ->YaZ o ->YUr origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YfNn start e y YOT YfNc ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>YfLu origin x z ev rec E)_ _ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfLx _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfLw k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros q Mark x r z At Bx Body Fl;exact(YfNo e ev cur gas M Fr(proj1(proj1 Live))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMt origin x z ev rec Gl W Bx Sx Sz Px).
Qed.
Lemma YfNs {F}(start origin e y:state 64 F)ev rec cur gas o:panSem.code start=Yi ->reached QG.entry_call start YOT e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->YdO origin e ev rec ->evaluate(YOT,e)=(o,y) ->YaZ o ->YdO origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YfNn start e y YOT YfNc ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>Ysj origin x z ev rec E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YkU _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros q Mark x r z At Bx Body Fl;exact(YfNo e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;split;[exact Sz|intros a A;rewrite W;[exact(proj2 Px a A)|right]].
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo&Hi);destruct A as([(off&L& ->)|Hi'] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
Theorem YfNt input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->cellP s ev rec a(memory s a) ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNQ input ctxt s0 k s t ev rec(n2w 62)(strlit "op_returndatacopy")YOT a D rdc_nullary rdc_lookup); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfNp start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.
Theorem YfNu input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->YZ s ->placeP s ev rec l ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfNR input ctxt s0 k s t ev rec l(n2w 62)(strlit "op_returndatacopy")YOT D rdc_nullary rdc_lookup); [|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfNq start _ y ev rec l cur gas o Cs Inside M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.
Theorem YfNv input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;pose proof(proj1 Sx)as St;set(en:=YaY s(n2w 62))in*.
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YUr s z ev rec).
{ intros z r Run Good;destruct rdc_nullary as(cost&R);pose proof rdc_lookup as Fn.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YOT FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YOT(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzY en z _ _ _(fun x=>YUr s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YfLu s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfNr start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfLt)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yjb)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YiI z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiI u t ev rec(f_equal(@Yx HostMemory.HostMemory)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
Theorem YfNw input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;set(en:=YaY s(n2w 62)).
pose proof(YiG _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y7U s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost&R);pose proof rdc_lookup as Fn.
pose proof(YGZ _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxw _ _ Fn)as Lookup.
destruct(YlE _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YOT FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfKl en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YOT(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YzY en z _ _ _(fun x=>YdO s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ysj s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfNs start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.
Import Qzq QUP QAt QfC QUg Qma QgC QeC QdU Qe0 Qbz.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Import QQ QY QaX Qae Qad Qaq Qbl QaT QG QZ QU Qaa Qac Qak Qaj Qhf QaA Qar QbY Qab Qau Qfw Qa8 Qbb Qat Qdi Qmh Q94.
Import SourceSemantics.
Import QhK.
  Theorem YfNx input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 62)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yae a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfNu input ctxt s0 k a out ev rec l cur gas D Root Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Lc Gc Gc2 Alc Rfc Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfNv input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(YfNw input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC5 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfi a ev rec Act)|exact(Yfi a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
apply(YUv a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YzP a ev rec hp x(Yfi a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfi a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YTM a ev rec base(w2n cap)hp(Yfi a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLj ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YSM ->YmA(w2n ev+i)8 x).
{ intros i I;unfold YmA;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfNt input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Lc Gc Gc2 Alc Rfc Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.
Theorem YfNy input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 62)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfNv input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfM3 a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfM4 a out bs tx msg fence first owns Ro); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yy)with scratchStart in Hi.
unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YfNw input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YSM ->YmA(w2n ev+i)8 x).
{ intros i I;unfold YmA;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfNt input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Lc Gc Gc2 Alc Rfc Call).
- exact C.
Qed.
Import list.
Import alist.
Import extra.
Import QuE QbDQ QbDR QbDS QV5.
  Lemma YfNz {F}(u t:state 64 F)args b ls rt rv ev:panSem.code u=Yi ->QJ.entry_call u(strlit "buffer_read")args b ls rt -> (forall vs o sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->w2n(Y8(memory u)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Y8(memory u)ev 24)+w2n(Y8(memory u)ev 32)) ->Yae u ev ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->globals t=globals u/\YdV u t(w2n(Y8(memory u)ev 24))(w2n(Y8(memory u)ev 32)).
Proof.
intros Cu En Ok Buf Run.
assert(Db:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)], (Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_|- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_|- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v|- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
destruct(Ok _ _ _ Av eq_refl eq_refl)as(From&To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp&_&Floor&Len&Cap).
assert(R:globals t=globals inner/\YdV inner t(w2n w)(w2n w0)).
{ apply(YbVm inner t w w0 w2 w1 rv);[exact Cu| | | | | | |exact Run];try(unfold inner,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia. }
destruct R as(G&W);split;[exact G|intros a A;apply W;lia].
Qed.
Lemma YfO0 {F}(e:state 64 F)ev cur gas bs:mapped e ->YH ev ->YF e ev ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->forall site args x p ls rt r z,reached YH8 e site x ->YN site(strlit "buffer_read")args ->Yae x ev ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)).
Proof.
intros Me Fr Ev Len Gas Fu Al Lim Base site args x p ls rt r z Y Here Buf En Body Flow.
assert(Mark:YfJO site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(YfJQ e x site(proj1 Me)Y Mark)as Lex.
pose proof(YfNh e x site args bs ev cur gas Me Fr Ev Len Gas Fu Al Lim Base Lex Here Buf)as Span.
pose proof(YJ _ _(proj1 Me)_ _ Y)as Cy.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YfNz x z args p ls rt rv ev Cy En Span Buf Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk6 _(YkF 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body).
Qed.
Definition YfO1(w:mlstring)f:=YX8 f||bool_decide(f=w).
Example reader_checked:Yjp(fun _=>false)(effect_function(YfO1(strlit "buffer_read"))5)YH8=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfO2 {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:Yjp mark(effect_function(YfO1 w)5)body=true ->panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcR body e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall q,mark q=true ->forall x r z,reached body e q x ->YjC e x ev rec ->evaluate(q,x)=(r,z) ->YaZ r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall site args x p ls rt r z,reached body e site x ->YN site w args ->YjC e x ev rec ->QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->globals z=globals x/\YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32))) -> (forall x z,globals z=globals x ->YdV x z(w2n(Y8(memory x)ev 24))(w2n(Y8(memory x)ev 32)) ->Yae x ev ->YaC x ev rec ->YaC z ev rec ->P x ->P z) ->P e ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(body,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDK e x z ev rec D Bx))).
refine(proj1(YBB body e Q T _(Yp0 _ _ Q T(YfO1 w)_ M 5)M mark _ body Check e o y(reached_root _ _) (conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfO1,YX8 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(YkU body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO8 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRh _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkF 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G&W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:YjC e z ev rec)by(apply(Y71 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:YjC e z ev rec)by(apply(Y71 e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.
Lemma YfO3 {F}(start e y:state 64 F)ev rec a v cur gas bs o:panSem.code start=Yi ->reached QG.entry_call start YH8 e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->cellP e ev rec a v ->evaluate(YH8,e)=(o,y) ->YaZ o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YfO2 start e y YH8(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YDD _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfO0 e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMr x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Lemma YfO4 {F}(start e y:state 64 F)ev rec l cur gas bs o:panSem.code start=Yi ->reached QG.entry_call start YH8 e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->placeP e ev rec l ->evaluate(YH8,e)=(o,y) ->YaZ o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YfO2 start e y YH8(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y6k _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yl z ev q=Yl u ev q).
{ intros q Q;unfold Yl;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfO0 e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMs x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.
Lemma YfO5 {F}(start origin e y:state 64 F)ev rec cur gas bs o:panSem.code start=Yi ->reached QG.entry_call start YH8 e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YaC e ev rec ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->YUr origin e ev rec ->evaluate(YH8,e)=(o,y) ->YaZ o ->YUr origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YfO2 start e y YH8(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>YfLu origin x z ev rec E)_ _ _ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfLx _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfLw k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfO0 e ev cur gas bs M Fr(proj1(proj1 Live))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfMt origin x z ev rec Gl W Bx Sx Sz Px).
Qed.
Lemma YfO6 {F}(start origin e y:state 64 F)ev rec cur gas bs o:panSem.code start=Yi ->reached QG.entry_call start YH8 e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yae e ev ->YZ e ->Yl e ev 32=Word cur ->Yl e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->YdO origin e ev rec ->evaluate(YH8,e)=(o,y) ->YaZ o ->YdO origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YfO2 start e y YH8(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>Ysj origin x z ev rec E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YkU _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(Yqp u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfO0 e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;split;[exact Sz|intros a A;rewrite W;[exact(proj2 Px a A)|right]].
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo&Hi);destruct A as([(off&L& ->)|Hi'] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
  Theorem YfO7 {F}(s t:state 64 F)ev rec(op:word 64)a:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ye9 ev rec a -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->cellP z ev rec a(memory s a)) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Hand Action Call;set(en:=YaY s op)in*.
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Theorem YfO8 {F}(s t:state 64 F)ev rec l(op:word 64):eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->placeP z ev rec l) ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=YaY s op)in*.
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeB u t ev rec(f_equal(@Yx _)End)(Y93 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem YfO9 {F}(s t:state 64 F)ev rec(op:word 64):eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->YUr s z ev rec) ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaY s op)in*.
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfLt)by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yjb)by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YiI z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yux entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiI u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
  Lemma YfOA {F}(s t:state 64 F)(data:bool)(P:state 64 F->Prop)z r:mapped s ->eval s Yaq=Some(ValWord(copy_code data)) ->evaluate(Yz,s)=(None,t) -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall e o y,Yj e=Yj s ->reached Yz s YH8 e ->Ya e(strlit "base")(n2w 3) ->evaluate(YH8,e)=(o,y) ->Yah o ->P y) ->evaluate(dispatcher,YaY s(copy_code data))=(r,z) ->Yah r ->P z.
Proof.
intros M Fetch Call Frame BodyR Step Flow.
pose proof(YiG Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
set(en:=YaY s(copy_code data))in*.
assert(Route:exists cost,Yge(copy_code data)dispatcher=Some(cost,Some(Ykl(copy_name data))))by(destruct data;eexists;reflexivity).
assert(Look:lookup_code Yi(copy_name data)(@nil(panSem.v 64))=Some((YfNj data),(FEMPTY,One)))by exact(Yxw _ _(copy_lookup_handler data)).
assert(LeafRule:forall v o' last,Yj v=Yj s ->reached Yz s(copy_leaf(YfNl data)(copy_length data))v ->evaluate(copy_leaf(YfNl data)(copy_length data),v)=(o',last) ->Yah o' ->P last).
{ intros v o' last Same Hv Run' Fl'.
eapply(YfNi v last _ _ o' P Frame(YJ _ _(proj1 M)_ _ Hv));[|exact Run'|exact Fl'].
intros ls fin' out En Base Body' Good'.
apply(BodyR(set_locals ls(dec_clock v))out fin' Same);[|exact Base|exact Body'|exact Good'].
eapply reached_child;[eapply reached_child;[exact Hv|apply seq_left_run]|eapply called_run;exact En]. }
apply(Ye1n en z(copy_code data)(copy_name data)(YfNj data)r P Frame Route Look eq_refl M);[|exact Step|exact Flow].
intros fin o Tick Body Good.
assert(Entry:QJ.entry_call en(copy_name data)[](YfNj data)FEMPTY One)by(exists[];split;[reflexivity|split;[rewrite(proj1 M:panSem.code en=Yi);exact Look|exact Tick]]).
destruct Route as(cost&R);pose proof(YGZ _ _ _ _ _ _ _ R(eq_refl:Ya en(strlit "op")(copy_code data))Dispatch)as Leaf.
set(u:=set_locals FEMPTY(dec_clock en))in*.
assert(Hit:reached Yz s(YfNj data)u)by(eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|eapply called_run;exact Entry]).
destruct data.
- change(evaluate(Dec(strlit "msg")One(YgZ 112)(copy_leaf(YfNl true)(copy_length true)),u)=(o,fin))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;destruct(eval u(YgZ 112))as[v|]eqn:Val;[|injection Body as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection Body as<- <-;contradiction].
lazymatch type of Body with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r' last]eqn:Body2 end;injection Body as<- <-.
lazymatch goal with|-P ?dest=>apply(Frame last dest eq_refl)end.
apply(LeafRule(set_var(strlit "msg")v u)r' last eq_refl);[|exact Body2|exact Good].
eapply reached_child;[exact Hit|apply dec_run;[exact Val|exact Sh]].
- exact(LeafRule u o fin eq_refl Hit Body Good).
Qed.
  Ltac copy_entry_facts s e ev Same Buf Arena:=let MG:=fresh "MG" in let Gs:=fresh "Gs" in assert(MG:Yx e=Yx s)by exact(f_equal(@Yx _)Same);assert(Gs:forall q,Yl e ev q=Yl s ev q)by(intros q;unfold Yl;rewrite(f_equal fst MG:memory e=memory s);reflexivity);let Be:=fresh "Be" in let Ae:=fresh "Ae" in assert(Be:Yae e ev)by exact(Yee s e ev MG Buf);assert(Ae:YZ e)by exact(YbJz s e(eq_sym(f_equal snd MG))Arena).
Theorem YfOB input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec a cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(copy_code data)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmS ev rec a ->Ye9 ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP s ev rec a(memory s a) ->evaluate(Yz,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfO7 s t ev rec _ a Fetch M Fr Gap Hand);[|exact Call].
intros z r Step Flow.
apply(YfOA s t data _ z r M Fetch Call(fun x y E=>cellP_data x y ev rec a(memory s a)(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaZ o)by(destruct o;exact Good||contradiction).
exact(YfO3 start e y ev rec a(memory s a)cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Cls Ra N32 N40 Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(cellP_data s e ev rec a(memory s a)MG Live)Body Fl).
Qed.
Theorem YfOC input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec l cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(copy_code data)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->placeP s ev rec l ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfO8 s t ev rec l _ Fetch M Fr Gap);[|exact Call].
intros z r Step Flow.
apply(YfOA s t data _ z r M Fetch Call(fun x y E=>placeP_data x y ev rec l(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaZ o)by(destruct o;exact Good||contradiction).
exact(YfO4 start e y ev rec l cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(placeP_data s e ev rec l MG Live)Body Fl).
Qed.
Theorem YfOD input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(copy_code data)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->Ya7 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfO9 s t ev rec _ Fetch M Fr Low Gap);[|exact Call].
intros z r Step Flow.
apply(YfOA s t data _ z r M Fetch Call(fun x y E=>YfLu s x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaZ o)by(destruct o;exact Good||contradiction).
exact(YfO5 start s e y ev rec cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap(YeB s e ev rec MG Sx)Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(YfLu s s e ev rec MG(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))Body Fl).
Qed.
Theorem YfOE input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(copy_code data)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yae s ev ->YZ s ->Yl s ev 32=Word cur ->Yl s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,s)=(None,t) ->YdO s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y7U s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Step Flow.
apply(YfOA s t data _ z r M Fetch Call(fun x y E=>Ysj s x y ev rec(f_equal(@Yx _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaZ o)by(destruct o;exact Good||contradiction).
exact(YfO6 start s e y ev rec cur gas(n2w 3)o Cs(reached_trans _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(Ysj s s e ev rec MG(conj Sx(fun _ _=>eq_refl)))Body Fl).
Qed.
  Theorem YfOF input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(data:bool)root stack ev rec tail l bs tx msg fence first cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(copy_code data)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yae a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfOC input ctxt s0 k a out data ev rec l cur gas D Root Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfOD input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(YfOE input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC5 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfi a ev rec Act)|exact(Yfi a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
apply(YUv a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YzP a ev rec hp x(Yfi a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfi a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YTM a ev rec base(w2n cap)hp(Yfi a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLj ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YSM ->YmA(w2n ev+i)8 x).
{ intros i I;unfold YmA;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfOB input ctxt s0 k a out data ev rec x cur gas D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.
Theorem copy_reserved input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(data:bool)root stack ev rec tail l bs tx msg fence first cur gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(copy_code data)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yae a ev ->YZ a ->Yl a ev 32=Word cur ->Yl a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yz,a)=(None,out) ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Ycx out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfOD input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yy)as Hl;change(w2n Yy)with scratchStart in Hl;lia).
apply(YfM3 a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfM4 a out bs tx msg fence first owns Ro); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yl.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yjg 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yo;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yy)with scratchStart in Hi.
unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YfOE input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YSM ->YmA(w2n ev+i)8 x).
{ intros i I;unfold YmA;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfOB input ctxt s0 k a out data ev rec x cur gas D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Ql8.
Module QCS.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ QgV QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qao Qaa QfG QaH QJ QY Qa4 FrameIterationWork QaR Qab QaA Qak QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qff Qao Qaa Qac FrameIterationWork Qaj Qbd QeU.
Import Parameters.
Import Qbq Qaq QaX Qcu Qeg.
Import SourceSemantics.
Local Opaque guestAst.
Import Q0J QQ QbCP QbCU Qzn QbCY QiH QbE QbCX Qar Qgk.
Import HostMemory.
Import Qq0 QaU QbD Qaq QbCe QBj QdS.
Import lemmas.
Import Qo7 QbCk Qi7 QHJ Qard Qem.
Import QeL SiteTracker.
Import QbCq Qa4 Qae Qbn.
Import QT QU QaZ QaY Qgn QfR QaM QQ QaA Qrl Qbb.
Import QeZ ProtectedGlobal Qa2 Qaa.
Import Qgc Qax QN Qeb QfL Qak QaP Qad.
Import alignment.
Import QXo Qan Qgc.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YfOG:=match Yh guestFn_op_keccak with|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _ q)))))))=>q|_=>panLang.Skip end.
Definition YfOH(p:prog 64):=match p with|DecCall name _ f[]_=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=YfOG) |_=>false end.
Lemma YfOI p:YfOH p=true ->p=YfOG.
Proof. unfold YfOH;destruct p;try discriminate;match goal with|-context[match ?es with[]=>_|_=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_&E);now apply bool_decide_spec in E. Qed.
  Lemma YfOJ {F}(s t:state 64 F)src len dst st pad out n a:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 -> (w2n a+8<=w2n st \/w2n st+200<=w2n a) ->(w2n a+8<=w2n pad \/w2n pad+136<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap F1 F2 Fit R1 R2 R3 E.
apply(YbnH s t src len dst st pad out n C St Pad D L As Ap F1 F2 Fit E(Yja a(memory s a))).
- unfold Yy8,YiA,YnO;cbn[Yja cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Import QbCt QfL Qeb Qbw Qax Qad Qom Qi7 QvK QeL QaY.
Lemma seq_split {F}(p q:prog 64)(s t:state 64 F)r:evaluate(Seq p q,s)=(r,t) -> (exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(r,t)) \/(r<>None/\evaluate(p,s)=(r,t)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[rr|]m]eqn:Pe;[right;injection E as<- <-;split;[discriminate|reflexivity]|left;exists m;split;[reflexivity|exact E]].
Qed.
  Definition YfOK:=match YfOG with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfOL:=match YfOK with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfOM:=match YfOL with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfON:=match YfOM with Seq p _=>p|_=>panLang.Skip end.
Definition YfOO:=match YfOM with Seq _ q=>q|_=>panLang.Skip end.
Definition YfOP:=match YfOO with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfOQ:=match YfOP with Seq p _=>p|_=>panLang.Skip end.
Definition YfOR:=match YfOP with Seq _ q=>q|_=>panLang.Skip end.
Definition YfOS:=match YfOR with Seq p _=>p|_=>panLang.Skip end.
Definition YfOT:=match YfOR with Seq _ q=>q|_=>panLang.Skip end.
Definition kt_pc:=match YfOT with Seq p _=>p|_=>panLang.Skip end.
Definition kt_ret:=match YfOT with Seq _ q=>q|_=>panLang.Skip end.
Example kt_shapes:YfOP=Seq YfOQ YfOR/\YfOR=Seq YfOS YfOT/\YfOT=Seq kt_pc kt_ret/\ YfOQ=panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")] /\ kt_ret=panLang.Return(panLang.Const(n2w 0)) /\ (exists args,YfOS=panLang.Call(Some(None,None))(strlit "stack_push")args) /\ (exists args,kt_pc=panLang.Call(Some(None,None))(strlit "pc_add")args).
Proof. cbv;repeat split;eexists;reflexivity. Qed.
  Definition YS0 {F}(root:prog 64)(e0:state 64 F)(R:state 64 F->Prop)f:=forall y args b ls sh o u,R y ->QJ.reached root e0(panLang.Call(Some(None,None))f args)y ->QJ.entry_call y f args b ls sh ->evaluate(b,set_locals ls(dec_clock y))=(o,u) ->Yah o ->R u.
  Lemma YfOU {F}(R:state 64 F->Prop)(RS:forall a b,Yx b=Yx a ->R a ->R b)root e0 key sh f args tail(s t:state 64 F)r:QJ.reached root e0(DecCall key sh f args tail)s -> (forall b ls rt,QJ.entry_call s f args b ls rt -> (forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaZ o ->R z) /\ (forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->evaluate(DecCall key sh f args tail,s)=(r,t) ->YaZ r ->R t.
Proof.
intros At Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(Call b ls rt Enter)as(Tail&Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction];apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
assert(AtT:QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)))by(eapply QJ.reached_child;[exact At|eapply QJ.continuation_run;eassumption]).
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as<- <-;match goal with|-R ?endp=>exact(RS z endp eq_refl(Tail v u z o B AtT Z Flow))end.
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with|-R ?endp=>exact(RS u endp eq_refl(Raised exn u B))end.
Qed.
  Lemma YfOV {F}(y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F): (forall a b,Yx b=Yx a ->R a ->R b) ->YS0 root e0 R(strlit "stack_push") ->YS0 root e0 R(strlit "pc_add") ->R y ->QJ.reached root e0 YfOR y ->evaluate(YfOR,y)=(r,z) ->YaZ r ->R z.
Proof.
intros RS RPush RPc Ry At Run Flow.
destruct kt_shapes as(_&Ept&Epc&_&Eret& (pa&Epush) & (ca&Epca)).
rewrite Ept in Run,At;pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_left_run _ _ _))as AtP;rewrite Epush in AtP.
destruct(seq_split _ _ _ _ _ Run)as[(m&P1&Rest)|(Nn&P1)].
- assert(Rm:R m).
{ rewrite Epush in P1;apply(YfJg R RS(strlit "stack_push")pa y m None);[|exact P1|exact Logic.I].
intros b ls sh o u En E Fl;exact(RPush y pa b ls sh o u Ry AtP En E Fl). }
pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtR;rewrite Epc in Rest,AtR.
pose proof(QJ.reached_child _ _ _ _ _ _ AtR(QJ.seq_left_run _ _ _))as AtC;rewrite Epca in AtC.
destruct(seq_split _ _ _ _ _ Rest)as[(m2&P2&Last)|(Nn2&P2)].
+assert(Rm2:R m2).
{ rewrite Epca in P2;apply(YfJg R RS(strlit "pc_add")ca m m2 None);[|exact P2|exact Logic.I].
intros b ls sh o u En E Fl;exact(RPc m ca b ls sh o u Rm AtC En E Fl). }
rewrite Eret in Last;destruct(YdHq _ _ _ _ Last)as(Mz&Gz).
apply(RS m2 z);[unfold Yx;rewrite Mz,Gz;reflexivity|exact Rm2].
+rewrite Epca in P2;apply(YfJg R RS(strlit "pc_add")ca m z r);[|exact P2|exact Flow].
intros b ls sh o u En E Fl;exact(RPc m ca b ls sh o u Rm AtC En E Fl).
- rewrite Epush in P1;apply(YfJg R RS(strlit "stack_push")pa y z r);[|exact P1|exact Flow].
intros b ls sh o u En E Fl;exact(RPush y pa b ls sh o u Ry AtP En E Fl).
Qed.
Import QaA Qq0.
  Definition kkept(hp0 a:word 64):=(w2n YG<=w2n a/\w2n a+8<=w2n hp0) \/w2n hp0+32<=w2n a.
  Lemma YfOW {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q:panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Yn x hp0 ->w2n hp0+32<=w2n Yy ->globals y=globals x|+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) -> (forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') -> (forall a b,Yx b=Yx a ->R a ->R b) ->YS0 root e0 R(strlit "stack_push") ->YS0 root e0 R(strlit "pc_add") ->QJ.reached root e0 YfOP y ->evaluate(YfOP,y)=(r,z) ->YaZ r ->R z.
Proof.
intros Cy Mk Hp HL32 Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_shapes as(Ev&_&_&Erel&_&_&_).
rewrite Ev in Run,At;destruct(seq_split _ _ _ _ _ Run)as[(m&P1&Rest)|(Nn&P1)].
- pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtN.
rewrite Erel in P1;destruct(YbVq y m hp0 Cy Mk P1)as(_&Mm&Gm).
assert(Rm:R m).
{ apply RB;[exact HL32| |].
- apply fmap_eq_flookup;intro key;rewrite Gm,Gy,!FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=key))as[<-|Nk];[unfold Yn in Hp;rewrite Hp;reflexivity|reflexivity].
- intros a A;rewrite Mm;exact(Ky a A). }
exact(YfOV m z r R root e0 RS RPush RPc Rm AtN Rest Flow).
- rewrite Erel in P1.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 6)(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])ltac:(vm_compute;reflexivity)y z _ Cy P1). }
destruct(YbM _ _ _ _ _ P1 Normal)as(_&_&_&_&_&_&_&_&_&Er&_).
exfalso;exact(Nn Er).
Qed.
Import Qq0 Qbc.
  Lemma YfOX {F} name args b ls sh(y u:state 64 F)ex:primitive_evm_safe_callee 6 name=true ->panSem.code y=Yi ->QJ.entry_call y name args b ls sh ->evaluate(b,set_locals ls(dec_clock y))=(Some(Exception(strlit "EvmErr")ex),u) ->False.
Proof.
intros S C(vs&_&L&_)E;rewrite C in L.
exact(YkF 6 name S vs b ls sh L(set_locals ls(dec_clock y))u ex C E).
Qed.
Example kt_read_shape:exists sh args,YfOO=DecCall(strlit "v")sh(strlit "u256_from_be")args YfOP.
Proof. cbv;do 2 eexists;reflexivity. Qed.
Example u256_safe:primitive_evm_safe_callee 6(strlit "u256_from_be")=true.
Proof. vm_compute;reflexivity. Qed.
Example u256_reader:arithmetic_reader 5(strlit "u256_from_be")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfOY {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q:panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Yn x hp0 ->w2n hp0+32<=w2n Yy ->globals y=globals x|+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) -> (forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') -> (forall a b,Yx b=Yx a ->R a ->R b) ->YS0 root e0 R(strlit "stack_push") ->YS0 root e0 R(strlit "pc_add") ->QJ.reached root e0 YfOO y ->evaluate(YfOO,y)=(r,z) ->YaZ r ->R z.
Proof.
intros Cy Mk Hp HL32 Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_read_shape as(sh&args&Eh);rewrite Eh in Run,At.
revert Run Flow;apply(YfOU R RS root e0(strlit "v")sh(strlit "u256_from_be")args YfOP y z r At);intros b ls rt Enter;split.
2:{ intros ex u E;exfalso;exact(YfOX _ _ _ _ _ y u ex u256_safe Cy Enter E). }
intros v u z1 o Rd AtT Tail Fl.
destruct(YAn y u(strlit "u256_from_be")_ _ _ _ _ u256_reader Cy Enter Rd)as(Mu&Gu).
apply(YfOW x(set_var(strlit "v")v(set_locals(locals y)u))z1 o R root e0 hp0 q);try assumption.
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Rd);exact Cy.
- cbn[set_var set_locals globals];rewrite Gu;exact Gy.
- intros a A;cbn[set_var set_locals memory];rewrite Mu;exact(Ky a A).
Qed.
Import ProtectedGlobal QaA Qi7.
  Lemma YfOZ {F}(s t:state 64 F)args r:panSem.code s=Yi ->evaluate(discard "keccak256" args,s)=(r,t) ->globals t=globals s.
Proof.
intros C E;apply fmap_eq_flookup;intro key.
assert(K:routine_keeps_global key 8(strlit "keccak256")=true)by(vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(YuO key 8)(discard "keccak256" args)K s t r C E).
Qed.
Example kt_hash_shape:YfOM=Seq YfON YfOO/\ exists src,YfON=discard "keccak256"[src;Var Local(strlit "n");Var Local(strlit "out")].
Proof. cbv;split;[reflexivity|eexists;reflexivity]. Qed.
  Lemma YfOa {F}(y:state 64 F)src b ls rt:panSem.code y=Yi ->QJ.entry_call y(strlit "keccak256")[src;Var Local(strlit "n");Var Local(strlit "out")]b ls rt ->exists nv,Ya y(strlit "n")nv.
Proof.
intros Cu(vs&Av&L&_).
assert(Dk:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[clear L|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
exists nv;unfold Ya.
cbn[extra.OPT_MMAP]in Av;destruct(eval y src)in Av;[|discriminate Av].
cbn[eval]in Av;destruct(FLOOKUP(locals y)(strlit "n"))as[w|]eqn:N in Av;[|discriminate Av].
destruct(FLOOKUP(locals y)(strlit "out"))in Av;[|discriminate Av].
rewrite N;injection Av;intros;subst;reflexivity.
Qed.
  Lemma YfOb {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q st pad:panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Ya y(strlit "out")hp0 ->Yn x hp0 ->w2n YG<=w2n hp0 ->w2n hp0+32<=w2n Yy ->FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->globals y=globals x|+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) -> (forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') -> (forall a b,Yx b=Yx a ->R a ->R b) ->YS0 root e0 R(strlit "stack_push") ->YS0 root e0 R(strlit "pc_add") ->QJ.reached root e0 YfOM y ->evaluate(YfOM,y)=(r,z) ->YaZ r ->R z.
Proof.
intros Cy Mk Mo Hp Hf Fit St Pad As Ap Sp Pf Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_hash_shape as(Es&src&Eh);rewrite Es in Run,At.
destruct(seq_split _ _ _ _ _ Run)as[(m&P1&Rest)|(Nn&P1)].
- pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtN.
rewrite Eh in P1.
pose proof(call_none _ _ y m P1)as(b0&ls0&rt0&v0&z00&En0&_);destruct(YfOa y src b0 ls0 rt0 Cy En0)as(nv&Mn).
pose proof(YfOZ y m _ None Cy P1)as Gm.
assert(Sty:FLOOKUP(globals y)(strlit "keccak_st")=Some(ValWord st)).
{ rewrite Gy,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;intro E;discriminate E|exact St]. }
assert(Pady:FLOOKUP(globals y)(strlit "keccak_pad")=Some(ValWord pad)).
{ rewrite Gy,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;intro E;discriminate E|exact Pad]. }
assert(Fr:w2n YG=2701132496)by reflexivity.
assert(HLv:w2n Yy=2952790016)by reflexivity.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Km:forall a,kkept hp0 a ->memory m a=memory y a).
{ intros a A;unfold kkept in A.
apply(YfOJ y m src(Var Local(strlit "n"))(Var Local(strlit "out"))st pad hp0 nv a Cy Sty Pady Mo Mn As Ap); [lia|lia|lia|lia|lia|lia|exact P1]. }
destruct(call_none _ _ y m P1)as(b&ls&rt&v&z0&En&Ev& ->).
refine(YfOY x(set_locals(locals y)z0)z r R root e0 hp0 q _ _ Hp Fit _ _ RB RS RPush RPc AtN Rest Flow).
+cbn[set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Ev);exact Cy.
+exact Mk.
+rewrite Gm;exact Gy.
+intros a A;rewrite(Km a A);exact(Ky a A).
- rewrite Eh in P1;exfalso.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 6)(discard "keccak256"[src;Var Local(strlit "n");Var Local(strlit "out")])ltac:(vm_compute;reflexivity)y z _ Cy P1). }
destruct(YbM _ _ _ _ _ P1 Normal)as(_&_&_&_&_&_&_&_&_&Er&_).
exact(Nn Er).
Qed.
Import Qak.
Example kt_bind_shapes: (exists sh args,YfOL=DecCall(strlit "s")sh(strlit "sat_word")args YfOM) /\ (exists sh,YfOK=DecCall(strlit "out")sh(strlit "alloc")[panLang.Const(n2w 32)]YfOL) /\ (exists sh,YfOG=DecCall(strlit "mark")sh(strlit "heap_mark")[]YfOK).
Proof. cbv;split;[|split];repeat eexists;reflexivity. Qed.
Example kt_callee_facts:primitive_evm_safe_callee 6(strlit "sat_word")=true/\arithmetic_reader 5(strlit "sat_word")=true/\ primitive_evm_safe_callee 6(strlit "alloc")=true/\primitive_evm_safe_callee 6(strlit "heap_mark")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YfOc {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q st pad:panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Ya y(strlit "out")hp0 ->Yn x hp0 ->w2n YG<=w2n hp0 ->w2n hp0+32<=w2n Yy ->FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->globals y=globals x|+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) -> (forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') -> (forall a b,Yx b=Yx a ->R a ->R b) ->YS0 root e0 R(strlit "stack_push") ->YS0 root e0 R(strlit "pc_add") ->QJ.reached root e0 YfOL y ->evaluate(YfOL,y)=(r,z) ->YaZ r ->R z.
Proof.
intros Cy Mk Mo Hp Hf Fit St Pad As Ap Sp Pf Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as((sh&args&E) &_);destruct kt_callee_facts as(Safe&Rd&_).
rewrite E in Run,At;revert Run Flow;apply(YfOU R RS root e0(strlit "s")sh(strlit "sat_word")args YfOM y z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(YfOX _ _ _ _ _ y u ex Safe Cy Enter Ex). }
intros v u z1 o Ev AtT Tail Fl.
destruct(YAn y u(strlit "sat_word")_ _ _ _ _ Rd Cy Enter Ev)as(Mu&Gu).
refine(YfOb x(set_var(strlit "s")v(set_locals(locals y)u))z1 o R root e0 hp0 q st pad _ Mk Mo Hp Hf Fit St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Ev);exact Cy.
- cbn[set_var set_locals globals];rewrite Gu;exact Gy.
- intros a A;cbn[set_var set_locals memory];rewrite Mu;exact(Ky a A).
Qed.
  Lemma YfOd {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 st pad:panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Yn x hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->globals y=globals x ->memory y=memory x -> (forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') -> (forall a b,Yx b=Yx a ->R a ->R b) ->YS0 root e0 R(strlit "stack_push") ->YS0 root e0 R(strlit "pc_add") ->QJ.reached root e0 YfOK y ->evaluate(YfOK,y)=(r,z) ->YaZ r ->R z.
Proof.
intros Cy Mk Hp Hf Hlim St Pad As Ap Sp Pf Gy My RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as(_& (sh&E) &_);destruct kt_callee_facts as(_&_&Safe&_).
rewrite E in Run,At;revert Run Flow;apply(YfOU R RS root e0(strlit "out")sh(strlit "alloc")[panLang.Const(n2w 32)]YfOL y z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(YfOX _ _ _ _ _ y u ex Safe Cy Enter Ex). }
intros v u z1 o Al AtT Tail Fl.
pose proof Enter as(vs&Args&Look&_);rewrite Cy in Look.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(bytes& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as Eb;subst bytes.
destruct(YdX(set_locals ls(dec_clock y))u(n2w 32)v Cy Arg Al)as(h&Orig&Room&Limit& -> &Mem&G).
assert(Eh:h=hp0).
{ unfold Yn in Hp;rewrite<-Gy in Hp;change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h))in Orig;rewrite Hp in Orig;injection Orig as Eq;exact(eq_sym Eq). }
subst h.
assert(W32:w2n(n2w 32:word 64)=32)by reflexivity.
assert(HL:w2n Yy=2952790016)by reflexivity.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
pose proof(Room Hlim)as R0;rewrite W32 in R0.
refine(YfOc x(set_var(strlit "out")(ValWord hp0)(set_locals(locals y)u))z1 o R root e0 hp0(Yab hp0(n2w 32))st pad _ Mk _ Hp Hf _ St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Al);exact Cy.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- lia.
- cbn[set_var set_locals globals];rewrite G;exact(f_equal(fun g=>g|+ (strlit "heap_ptr",ValWord(Yab hp0(n2w 32))))Gy).
- intros a _;cbn[set_var set_locals memory];rewrite Mem;change(memory y a=memory x a);rewrite My;reflexivity.
Qed.
  Lemma YfOe {F}(x z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 st pad:panSem.code x=Yi ->Yn x hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG -> (forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') -> (forall a b,Yx b=Yx a ->R a ->R b) ->YS0 root e0 R(strlit "stack_push") ->YS0 root e0 R(strlit "pc_add") ->QJ.reached root e0 YfOG x ->evaluate(YfOG,x)=(r,z) ->YaZ r ->R z.
Proof.
intros Cx Hp Hf Hlim St Pad As Ap Sp Pf RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as(_&_& (sh&E));destruct kt_callee_facts as(_&_&_&Safe).
rewrite E in Run,At;revert Run Flow;apply(YfOU R RS root e0(strlit "mark")sh(strlit "heap_mark")[]YfOK x z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(YfOX _ _ _ _ _ x u ex Safe Cx Enter Ex). }
intros v u z1 o Mkr AtT Tail Fl.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cx YOx Look)as ->.
destruct(Yml(set_locals ls(dec_clock x))u(Var Global(strlit "heap_ptr"))hp0 v Hp Mkr)as(-> & ->).
refine(YfOd x(set_var(strlit "mark")(ValWord hp0)(set_locals(locals x)(empty_locals(set_locals ls(dec_clock x)))))z1 o R root e0 hp0 st pad _ _ Hp Hf Hlim St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- exact Cx.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- reflexivity.
- reflexivity.
Qed.
Import QhK.
  Definition Ysn:=Yh guestFn_op_keccak.
Lemma YfOf:Yjp YfOH(effect_function YfNN 5)Ysn=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.
  Definition kkeys:=map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Lemma YfOg {F}(s t:state 64 F)f args p ls rt r: (f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->panSem.code s=Yi ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->forall key,List.In key kkeys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name C(vs&_&L&_)E key In;rewrite C in L.
refine(YbK key 8 f _ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct Name as[->|[->| ->]];destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
  Lemma YfOh {F}(s t:state 64 F)args p ls rt r:panSem.code s=Yi ->QJ.entry_call s(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->forall key,List.In key(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C(vs&_&L&_)E key In;rewrite C in L.
refine(YbK key 8(strlit "extend_memory")_ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct In as[<-|[<-|[]]];vm_compute;reflexivity.
Qed.
Import Qbr Qo4 QgP.
  Lemma YfOi {F}(s t:state 64 F)ret:mapped s ->YZ s ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->YZ t.
Proof. intros M A E;exact(Yv0 walk_helpers YbHE(Yh guestFn_stack_push)ltac:(vm_compute;reflexivity)s t _ M A E Logic.I). Qed.
  Lemma YfOj {F}(s t:state 64 F)args p ls rt r:panSem.code s=Yi ->QJ.entry_call s(strlit "stack_push")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->forall key,List.In key(map strlit["heap_ptr";"keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C(vs&_&L&_)E key In;rewrite C in L.
refine(YbK key 8(strlit "stack_push")_ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
Import QeU QdS Q1V QNz QBj Ql8 QbW QiH Qaa QbE Qzn Qff QhK Qac QbD QY QHJ QGa Qo3 Qar.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YfOk {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:panSem.code start=Yi ->reached QG.entry_call start Ysn e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall x z,Yx z=Yx x ->P x ->P z) -> (forall site f args,YcP f=true ->YN site f args ->YcR Ysn e P site f args) -> (forall u z amount rv,mapped u ->P u ->YaC u ev rec ->Yae u ev ->YZ u ->Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydc,u)=(Some(panSem.Return rv),z) ->P z) -> (forall x z,w2n hp0+32<=w2n Yy ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->YaC x ev rec ->YaC z ev rec ->P x ->P z) ->Yn e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yy ->FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->P e ->YaC e ev rec ->Yae e ev ->YZ e ->evaluate(Ysn,e)=(o,y) ->YaZ o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\YjC e x ev rec/\Yn x hp0/\ FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yx z=Yx x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDK e x z ev rec D Bx)|]].
unfold Yn in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YBB Ysn e Q T _(Yp0 _ _ Q T YfNN _ M 5)M YfOH _ Ysn YfOf e o y(reached_root _ _) (conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfNN in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfOg x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkU Ysn e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfOg x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(YkU Ysn e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(Yjs x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHH x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YO8 Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YRh _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yk6 _(YkF 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfOh x z args Ydc ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yn in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfOI in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yy=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yy ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:YjC e y' ev rec)by(apply(Y71 e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yn in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YS0 Ysn e Q(strlit "stack_push")).
{ unfold YS0;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(YkU Ysn e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfOj y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(YbK(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YEj y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Ydc1(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfOi(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yn in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YRt(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YS0 Ysn e Q(strlit "pc_add")).
{ unfold YS0;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfOg y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(YkU Ysn e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(Yjs y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YHH y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yn in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfOe x z r Q Ysn e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
End QCS.
Module QbDT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qae Qad Qbb Qao Qat QZ Qa6 QN QT QnJ.
Import Parameters SourceSemantics.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qma QfC Qbz Qat Qa3.
Import QT QN QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import QaC Qbs ProtectedGlobal.
Import QZ QDC Qa3 Qub Qwi QfC Qbz Qat Qae Qad Qgz QAt Qkj QeC Qma.
Open Scope N_scope.
Import Q3o QeC QfC QaQ Qbl Qa0 QaC Qbh QaK QeG Qbi.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
  Definition YfOl {F}(en:state 64 F)(hp0:word 64)bs tx msg owns a:=exists old fresh warm,List.Forall2(YaV en bs)(block_rows++[YaJ])old/\ List.Forall2(YaV en tx)tx_rows fresh/\List.Forall2(YaV en msg)message_access_rows warm/\ Ydd en hp0 owns((old++fresh)++warm) /\YiJ bs tx msg((old++fresh)++warm)a.
Lemma YfOm {F}(en:state 64 F)hp0 bs tx msg fence first owns:Y7 en bs tx msg fence first owns ->Yn en hp0 ->forall a,YfOl en hp0 bs tx msg owns a ->w2n a+8<=w2n hp0.
Proof.
intros(h&old0&fresh0&warm0&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr0&Unique&Bounds)Ptr.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
intros a(old&fresh&warm&B0&T0&W0&Gr& [B|[T|[Msg|(r&b&n&I&Seg&Cell)]]]);unfold YC in*;try lia.
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcI en hp0 _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
Qed.
  Lemma YfOn {F}(en x:state 64 F)hp0 stop bs tx msg fence first frames owns:Y7 en bs tx msg fence first owns -> (forall p r,List.In(p,r)frames ->forall b len,YeO en p b len ->owns b len/\w2n msg+176<=w2n b) -> (forall p r,List.In(p,r)frames ->YcF en p r) ->Yn en hp0 ->Yn x stop ->aligned 3 stop ->w2n hp0<=w2n stop<=w2n Yy ->FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs x=memaddrs en ->be x=be en -> (forall a,YfOl en hp0 bs tx msg owns a ->memory x a=memory en a) -> (forall p r,List.In(p,r)frames ->forall tab,Yl en p 136=panSem.Word tab ->memory x(p+n2w 136)%w=memory en(p+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory x(tab+n2w i)%w=memory en(tab+n2w i)%w) ->Ycx x bs tx msg fence first frames.
Proof.
intros Rt Res Full H0 Hx Al Span BG TG Dom Be Kl Five.
exists owns;split.
- apply(Yewi en x bs tx msg fence first hp0 stop owns Rt H0 Hx Al Span BG TG Dom Be).
intros o f w B T W G a A;apply Kl;exists o,f,w;auto.
- intros p r I b len Seg.
destruct(Full p r I)as(tab&keys&nodes&ord&cap&size&stride&P136&_).
destruct(Five p r I tab P136)as(K136&Kh).
exact(Res p r I b len(YCc en x p tab b len P136 K136 Kh Seg)).
Qed.
End QbDT.
Module QAe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab Qax QdL QZ.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qae Qad Qbb Qao QZ Qa6 Qaa QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f QaS Qac QPr.
Import SourceAllocation.
Import QD7 QfC Qsf Qbz QUg Qa3 QwD QbW Qcn Qej QtN.
Import QT QN QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import QZ Qak QbD Qaq Qac QbK QDC Qa3 Qub Qwi QeU Qar Qaa Qaj Qvi QYz QUg QfC Qsf Qbz QwD QaS Qae Qad QbW Qcn Qej QtN QaG Qgz QAt Qkj QeC.
Open Scope N_scope.
Import QU2 Qkj QAt QVr QdU QbD QxP QeC Qsf Qbs Qad Qbw Qax QlD QCS Qq0.
Local Opaque Yi guestAst evaluate.
  Lemma YfOo {F}(x y:state 64 F)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->memory y=memory x ->memaddrs y=memaddrs x -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall low,YaK low(globals x) ->YaK low(globals y)) ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N Mem Dom Gk Grow(Sx&Px&Plx&L88).
destruct(YTf x ev rec tail Px)as(hp&Hp).
split;[|split;[apply(YUv x y root stack ev rec tail hp N Px Hp Dom Grow);intros;rewrite Mem;reflexivity|]].
- unfold YaC,Y3B,Ya7,YF,empty_word,Yg8,Yvi,Yl in*.
rewrite !Gk by(intro E;discriminate E);rewrite ?Mem;exact Sx.
- unfold YDQ,Yl in*;rewrite ?Mem;exact(conj Plx L88).
Qed.
  Import QeL Qbc Ql8 QdS Qwi Qar Q1V QbW QiH Qaa QbE Qzn QhK Qac QY QHJ Qo3.
Local Opaque Yi guestAst evaluate.
  Lemma reader_invocation {F} root(start:state 64 F)(Q:state 64 F->Prop)f:arithmetic_reader 5 f=true ->(forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->mapped start ->forall site args,YN site f args ->YcR root start Q site f args.
Proof.
intros Rd Same M site args Here x p ls rt r t At Qx Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YAn x t f args p ls rt r Rd(proj1 Mx)Enter Body)as(Mt&Gt).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
apply(Same x t);[unfold Yx;rewrite Mt,Gt;reflexivity|exact Dom|exact Be|exact Qx].
Qed.
Lemma YfOp:arithmetic_reader 5(strlit "extend_memory_cost1")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Ywr {F} root(start:state 64 F)ev rec:mapped start ->YH ev ->forall site f args,(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->YN site f args ->YcR root start(fun x=>YaC x ev rec/\Yae x ev/\YZ x)site f args.
Proof.
intros M Fr site f args Name Here x p ls rt r t At(Sx&Bf&Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Se:YcP f=true)by(destruct Name as[->|[->| ->]];reflexivity).
pose proof(Ydz4 root start ev rec M Fr site f args Se Here x p ls rt r t At Sx Enter Body Fl)as St.
pose proof(copy_keys x t f args p ls rt r Name Mx Enter Body)as K.
pose proof(proj1(proj1 Sx))as Vx.
split;[exact St|split].
- apply(Yjs x t ev);[apply K;cbn;tauto| |exact Bf].
destruct Name as[->|[->| ->]].
+pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YGv Look)as ->.
exact(Y6m(set_locals ls(dec_clock x))t ev r Mx Fr Vx Body Fl).
+exact(YHH x t(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
+exact(YHH x t(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaI;rewrite !K by(cbn;auto);auto.
Qed.
Import Qe0.
Local Opaque Yi guestAst evaluate.
Lemma YfOq:arithmetic_reader 5(strlit "require_not_static")=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfOr {F}(start e:state 64 F)body rootf stack ev rec tail l bs tx msg fence first:panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->nested_frames rootf stack((ev,rec)::tail) ->forall site args,YN site(strlit "extend_memory")args ->YcR body e(fun x=>(xinv ev rec tail l x/\Ycx x bs tx msg fence first((ev,rec)::tail)) /\Yae x ev/\YZ x)site(strlit "extend_memory")args.
Proof.
intros Cs Root M N site args Here x p ls rt r t At((Lx& (owns&Rt&Res)) &Bf&Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
destruct(YTf x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&Asep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS x ev rec Sx)as Low.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,(w2n a+8<=scratchStart \/(w2n rec<=w2n a/\(w2n a<w2n ev \/(w2n ev+48<=w2n a)))) ->memory t a=memory x a).
{ intros a[A|(A&B)];[exact(Lz a A)|apply Hz;[exact A|..]];intro E;subst a;rewrite Off in B by lia;lia. }
assert(Kh:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros kk I;apply Kz;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Owned:forall a,Yev x ev a ->memory t a=memory x a).
{ intros a A;apply Keep.
destruct(Yf8y x ev rec hp a(Yfi x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]]; [left;exact X|right;split;[lia|left;exact(proj2 X)]|right;rewrite Off by lia;split;[lia|right;lia]|right;rewrite Off by lia;split;[lia|right;lia]]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply Keep;right;split;[lia|right;lia]).
assert(Grow:forall low,YaK low(globals x) ->YaK low(globals t)).
{ intros low(h&H&B);exists h;rewrite(Kh(strlit "heap_ptr")(or_introl eq_refl));exact(conj H B). }
split;[split;[split;[exact Sz|split]|]|exact(conj Bz Az)].
- apply(YUv x t rootf stack ev rec tail hp N Px Hp Dom Grow Owned KH).
intros pp q b len In Rs a Cw.
destruct(YIc x pp q b len a(Yfi x pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply Keep;left;lia.
- unfold YDQ,Yl in*;rewrite !Hz by first[rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia];exact(conj Plx L88).
- pose proof Rt as(h&old&fresh&warm&H&Ah&Hi&_).
exists owns;split.
+apply(YGl x t bs tx msg fence first h h owns Rt H); [unfold Yn in*;rewrite(Kh _(or_introl eq_refl));exact H|exact Ah|lia|exact(Kh _(or_intror(or_introl eq_refl)))|exact(Kh _(or_intror(or_intror(or_introl eq_refl))))|exact Dom|exact Be|].
intros a A;apply Lz;change(w2n Yy)with scratchStart in Hi;lia.
+intros pp q[E|I]b len Seg.
*injection E as E1 E2;subst pp q.
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
pose proof Order as(O1&O2&O3&O4&O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(YCc x t ev tab b len P136);[|intros i Ii|exact Seg].
-- apply Owned;left;exists tab;split;[exact P136|right;left;reflexivity].
-- apply Owned;left;exists tab;split;[exact P136|right;right;left].
rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
*destruct(Ymd _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(Yfi x pp q(Tl pp q I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res pp q(or_intror I)b len);apply(YCc x t pp tab' b len Q136);[|intros i Ii|exact Seg].
-- apply KH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
-- apply KH;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
  Lemma YfOs {F} root(start:state 64 F)ev:mapped start ->forall site args,YN site(strlit "alloc")args ->YcR root start(fun x=>Yae x ev/\YZ x)site(strlit "alloc")args.
Proof.
intros M site args Here x p ls rt r t At(Bf&Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOX _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(bytes& -> &Arg& ->).
destruct(YdX(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h&Orig&Room&Limit&_&Mem&G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord h))in Orig.
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction Nk;exact(eq_sym E)|reflexivity]. }
assert(Gq:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yab h bytes))).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split.
- apply(Yjs x t ev);[apply Gk;intro E;discriminate E|intros i _;unfold Yl;rewrite Mem;reflexivity|exact Bf].
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) & (O1&O2&O3&O4&O5&A1&A2&A3)).
rewrite Orig in Hp;injection Hp as<-.
change(w2n Yy)with scratchStart in Room,Limit.
pose proof(Room O2)as Up.
exists(Yab h bytes),fp,sp;split;[split;[exact Gq|split;[rewrite Gk by(intro E;discriminate E);exact Fp|rewrite Gk by(intro E;discriminate E);exact Spp]]|].
repeat split;try lia;[exact(Ymf h bytes)|exact A2|exact A3].
Qed.
End QAe.
Module QbDU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab QdL QZ.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qae Qad Qbb Qao QZ Qa6 Qaa QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f QaS Qac QPr.
Import SourceAllocation.
Import QD7 QfC Qsf Qbz QUg Qa3 QwD.
Import QT QN QaP Qao Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import QZ Qak QbD Qaq Qac QDC Qa3 Qub Qwi QLm QeU Qar Qaa QYz QUg QfC Qsf Qbz QwD QaS Qae Qad Qgz QAt Qkj QeC.
Open Scope N_scope.
Import QeC QfC QaQ.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
Import QU2 QLm Qkj QAt QVr QdU QbD Qsf QbDT Q3O.
Local Opaque Yi guestAst evaluate.
  Definition YfOt {F}(en x:state 64 F)(frames:list(word 64*word 64)):=forall p r,List.In(p,r)frames ->forall tab,Yl en p 136=panSem.Word tab ->memory x(p+n2w 136)%w=memory en(p+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory x(tab+n2w i)%w=memory en(tab+n2w i)%w.
Definition YfOu {F}(en x:state 64 F)hp0 bs tx msg owns(frames:list(word 64*word 64)):= (forall a,YfOl en hp0 bs tx msg owns a ->memory x a=memory en a) /\YfOt en x frames.
  Lemma YfOv {F} root(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg fence first owns:mapped start ->nested_frames rootf stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->forall site f args,YcP f=true ->YN site f args ->YcR root start(fun x=>xinv ev rec tail l x/\YfOu en x hp0 bs tx msg owns((ev,rec)::tail))site f args.
Proof.
intros M N Ren H0 site f args Se Here x p ls rt r t At(Lx& (Fl&Ff))Enter Body Fl0.
split;[exact(YfGy root start rootf stack ev rec tail l M N site f args Se Here x p ls rt r t At Lx Enter Body Fl0)|].
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YTf x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&Stk) &Bank&Rx).
pose proof Stk as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YEI root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl0)as(_&_&Words).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YuS x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YmS ev rec a ->YuS x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YDD root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl0))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YmS ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
assert(Owned:forall a,Yev x ev a ->memory t a=memory x a).
{ intros a A.
pose proof(YTM x ev rec base(w2n cap)hp(Yfi x ev rec Act)Fe Hp Low Fit ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf8y x ev rec hp a(Yfi x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia]).
pose proof Ren as(h0&_&_&_&H0' &_&Hi0&_).
unfold Yn in H0,H0';rewrite H0 in H0';injection H0' as<-.
change(w2n Yy)with scratchStart in Hi0.
split.
- intros a A;rewrite(Words a ltac:(pose proof(YfOm en hp0 bs tx msg fence first owns Ren H0 a A);lia));exact(Fl a A).
- intros pp q I tab T;destruct(Ff pp q I tab T)as(K136&Kh).
assert(Tx:Yl x pp 136=panSem.Word tab)by(unfold Yl in*;rewrite K136;exact T).
destruct I as[E|I].
+injection E as E1 E2;subst pp q.
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite Tx in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
split;[rewrite<-K136;apply Owned;left;exists tab;split;[exact Tx|right;left;reflexivity]|].
intros i Ii;rewrite<-(Kh i Ii);apply Owned;left;exists tab;split;[exact Tx|right;right;left].
rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+destruct(Ymd _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(Yfi x pp q(Tl pp q I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
rewrite Tx in Q136;injection Q136 as<-.
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
split;[rewrite<-K136;apply KH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;rewrite<-(Kh i Ii);apply KH;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
Lemma YfOw {F}(en x y:state 64 F)hp0 bs tx msg owns frames:memory y=memory x ->YfOu en x hp0 bs tx msg owns frames ->YfOu en y hp0 bs tx msg owns frames.
Proof. intros Mem(Fl&Ff);split;[intros a A;rewrite Mem;exact(Fl a A)|intros p r I tab T;rewrite !Mem;exact(Ff p r I tab T)]. Qed.
  Lemma frozen_frame {F}(en x y:state 64 F)hp0 bs tx msg fence first owns frames:Y7 en bs tx msg fence first owns ->Yn en hp0 -> (forall p r,List.In(p,r)frames ->YH p/\YcF en p r) -> (forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->YfOu en x hp0 bs tx msg owns frames ->YfOu en y hp0 bs tx msg owns frames.
Proof.
intros Ren H0 Fr Keep(Fl&Ff);split.
- intros a A;rewrite Keep by(left;exact(YfOm en hp0 bs tx msg fence first owns Ren H0 a A));exact(Fl a A).
- intros p r I tab T;destruct(Ff p r I tab T)as(K136&Kh).
destruct(Fr p r I)as(Fp&Pk).
pose proof Pk as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite T in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof Fp as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n p)in Pf.
split;[rewrite Keep by(right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);exact K136|].
intros i Ii;rewrite Keep by(right;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia);exact(Kh i Ii).
Qed.
Import QeL Ql8 QdS Qwi Qar QiH Qaa QbE Qzn QhK Qac QY Qo3 Qe0 Qq0 Qad QlD Qbs.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
  Lemma YfOx {F}(start e en:state 64 F)body rootf stack ev rec tail l hp0 bs tx msg fence first owns:panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->nested_frames rootf stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->forall site args,YN site(strlit "extend_memory")args ->YcR body e(fun x=>(xinv ev rec tail l x/\YfOu en x hp0 bs tx msg owns((ev,rec)::tail)) /\Yae x ev/\YZ x)site(strlit "extend_memory")args.
Proof.
intros Cs Root M N Ren H0 site args Here x p ls rt r t At((Lx& (Fz&Ff)) &Bf&Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
destruct(YTf x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&Asep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS x ev rec Sx)as Low.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,(w2n a+8<=scratchStart \/(w2n rec<=w2n a/\(w2n a<w2n ev \/(w2n ev+48<=w2n a)))) ->memory t a=memory x a).
{ intros a[A|(A&B)];[exact(Lz a A)|apply Hz;[exact A|..]];intro E;subst a;rewrite Off in B by lia;lia. }
assert(Kh:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros kk I;apply Kz;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Owned:forall a,Yev x ev a ->memory t a=memory x a).
{ intros a A;apply Keep.
destruct(Yf8y x ev rec hp a(Yfi x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]]; [left;exact X|right;split;[lia|left;exact(proj2 X)]|right;rewrite Off by lia;split;[lia|right;lia]|right;rewrite Off by lia;split;[lia|right;lia]]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply Keep;right;split;[lia|right;lia]).
assert(Grow:forall low,YaK low(globals x) ->YaK low(globals t)).
{ intros low(h&H&B);exists h;rewrite(Kh(strlit "heap_ptr")(or_introl eq_refl));exact(conj H B). }
split;[split;[split;[exact Sz|split]|]|exact(conj Bz Az)].
- apply(YUv x t rootf stack ev rec tail hp N Px Hp Dom Grow Owned KH).
intros pp q b len In Rs a Cw.
destruct(YIc x pp q b len a(Yfi x pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply Keep;left;lia.
- unfold YDQ,Yl in*;rewrite !Hz by first[rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia];exact(conj Plx L88).
- pose proof Ren as(h0&_&_&_&H0' &_&Hi0&_).
unfold Yn in H0,H0';rewrite H0 in H0';injection H0' as<-.
change(w2n Yy)with scratchStart in Hi0.
split.
+intros a A;rewrite(Lz a ltac:(pose proof(YfOm en hp0 bs tx msg fence first owns Ren H0 a A);lia));exact(Fz a A).
+intros pp q I tab T;destruct(Ff pp q I tab T)as(K136&Kh5).
assert(Tx:Yl x pp 136=panSem.Word tab)by(unfold Yl in*;rewrite K136;exact T).
destruct I as[E|I].
*injection E as E1 E2;subst pp q.
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite Tx in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
split;[rewrite<-K136;apply Owned;left;exists tab;split;[exact Tx|right;left;reflexivity]|].
intros i Ii;rewrite<-(Kh5 i Ii);apply Owned;left;exists tab;split;[exact Tx|right;right;left].
rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
*destruct(Ymd _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(Yfi x pp q(Tl pp q I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
rewrite Tx in Q136;injection Q136 as<-.
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
split;[rewrite<-K136;apply KH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;rewrite<-(Kh5 i Ii);apply KH;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
Import QUP QUg.
Local Opaque Yi guestAst evaluate.
  Lemma YfOy {F}(en x y:state 64 F)root stack ev rec tail l hp0:nested_frames root stack((ev,rec)::tail) ->Yn en hp0 ->Yu2 en ev rec tail ->YfOt en x((ev,rec)::tail) ->globals y=globals x ->memaddrs y=memaddrs x -> (forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N H0 Pen Five G Dom Keep(Sx&Px&Plx&L88).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcS x ev rec Sx)as Low.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(KS:forall a,scratchStart<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
split;[exact(YdzQ x y ev rec Fe Gap G(fun a A=>KS a ltac:(lia))Sx)|split].
- destruct(YTf x ev rec tail Px)as(hp&Hp).
pose proof Pen as(ActE&TlE&_).
pose proof Px as(Act&Tl&_).
apply(YUv x y root stack ev rec tail hp N Px Hp Dom).
+intros low L;unfold YaK in*;rewrite G;exact L.
+intros a A.
pose proof ActE as(tabE&ke&ne&oe&ce&se&ste&PE&_).
destruct(Five ev rec(or_introl eq_refl)tabE PE)as(K136&Kh).
assert(Tx:Yl x ev 136=panSem.Word tabE)by(unfold Yl in*;rewrite K136;exact PE).
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&Own&_).
rewrite Tx in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
destruct A as[(tab&T&D)|(l0&Lw&i&Ii& ->)].
*rewrite Tx in T;injection T as<-.
destruct D as[->|[->|[(Lo1&Hi1)|(nds&cpp&Cb&N40&C80&Lo2&Hi2)]]].
-- apply KS;rewrite Off by lia;lia.
-- apply KS;rewrite Off by lia;lia.
-- apply KS;lia.
-- assert(OwnE:Yev en ev a).
{ left;exists tabE;split;[exact PE|right;right;right;exists nds,cpp].
split;[exact Cb|split;[|split;[|split;[exact Lo2|exact Hi2]]]];unfold Yl in*.
- rewrite<-(Kh 40 ltac:(cbn;tauto));exact N40.
- rewrite<-(Kh 80 ltac:(cbn;tauto));exact C80. }
destruct(YzP en ev rec hp0 a(Yfi en ev rec ActE)Fe H0 OwnE)as[X|[X|[->| ->]]].
++apply Keep;left;exact X.
++apply KS;lia.
++apply KS;rewrite Off by lia;lia.
++apply KS;rewrite Off by lia;lia.
*destruct Own as(l1&data&count&c&L1&_&Sl&Lp&_).
rewrite Lw in L1;injection L1 as<-.
apply KS;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+intros a A;apply KS;lia.
+intros pp q b len In Rs a Cw.
pose proof(TlE pp q In)as Pq.
pose proof Pq as(tq&kq&nq&oq&cq&sq&stq&Q136&_).
destruct(Five pp q(or_intror In)tq Q136)as(K136&Kh).
pose proof(YCc en x pp tq b len Q136 K136 Kh Rs)as RsE.
destruct(YIc en pp q b len a(Yfi en pp q Pq)RsE Cw)as(h&Hh&Lo&Hi).
unfold Yn in H0;rewrite H0 in Hh;injection Hh as<-.
apply Keep;left;lia.
- unfold YDQ,Yl in*;rewrite !KS by(rewrite Off by lia;lia);exact(conj Plx L88).
Qed.
Lemma YfOz {F}(x y:state 64 F)ev:YH ev ->globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->Yae x ev ->YZ x ->Yae y ev/\YZ y.
Proof.
intros Fe G KS Bf Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
split;[apply(Yjs x y ev);[rewrite G;reflexivity| |exact Bf]|unfold YZ,YaI in*;rewrite G;exact Ba].
intros i I;unfold Yl;apply KS;unfold YnG in I;rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End QbDU.
Module QbDV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL QZ.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qae Qad Qbb QU Qao Qlp Qat QZ Qa6 Qaa QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q2f QaS QPr.
Import SourceAllocation.
Import QD7 Qma QfC Qsf Qbz Qat QUg Qa3 QG3 QbW.
Import QT QN QU QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ QbK QDC Qa3 Qub Qwi Qar Qaa Qvi QUg QfC Qsf Qbz Qat QaS Qae Qad QG3 QbW QaG Qgz QAt Qkj QeC Qma.
Open Scope N_scope.
Import QeC QfC QaQ.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
Import QU2 Qkj QAt QVr QdU Qsf QbDT.
Local Opaque Yi guestAst evaluate.
Import QbDU ProtectedGlobal.
Import Qbu Qvi Qe0.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
  Lemma YfP0 {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev -> (forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall i,i<=232 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w) -> (forall off,off<64 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w) ->YaC s ev rec ->YaC t ev rec.
Proof.
intros(Lo&Roof&_)Gap Kg Mev Mrec((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yl t ev i=Yl s ev i)by(intros i Small;unfold Yl;apply Mev;exact Small).
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(apply Kg;cbn;tauto).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(apply Kg;cbn;tauto).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(apply Kg;cbn;tauto).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr"))by(apply Kg;cbn;tauto).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr"))by(apply Kg;cbn;tauto).
split;[|split].
- split;[unfold YF;now rewrite Gev|split;[now rewrite Gcur|split;[unfold empty_word in*;now rewrite Gemp|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gsp,Gfp;exact Facts.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gsp;exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yl t rec off=Yl s rec off)by(intros off Small;unfold Yl;apply Mrec;exact Small).
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in*.
change(Y0E(theWord(Yl t rec 48))(theWord(Yl t rec 56))=true);now rewrite !K by lia.
Qed.
  Definition YfP1:=map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr";"bs";"ts"].
Lemma YfP2 {F}(s t:state 64 F)r key:panSem.code s=Yi ->List.In key YfP1 ->evaluate(Yh guestFn_log_append,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C In E.
assert(K:ProtectedGlobal.globals_check key(routine_keeps_global key 8)(Yh guestFn_log_append)=true)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(YuO key 8)_ K s t r C E).
Qed.
Import QbAV QB6 QaP QG3 QbAY QbB4 QbB5 Qgi QfC QUg Qma Qsf QUP.
Local Opaque Yi guestAst evaluate.
  Definition YfP3 {F}(en:state 64 F)hp0 bs tx msg owns(tail:list(word 64*word 64))a:=YfOl en hp0 bs tx msg owns a \/exists p r b len,List.In(p,r)tail/\YeO en p b len/\YC b len a.
  Definition YfP4 {F}(en s:state 64 F)ev hp0 bs tx msg owns tail:=forall l data count cap,Yl s ev 88=panSem.Word l ->Yfa s l data count cap ->w2n data+8*cap<=w2n l ->w2n data<scratchStart ->w2n data+8*cap<=scratchStart/\forall a,YfP3 en hp0 bs tx msg owns tail a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a.
Lemma YfP5 {F}(en:state 64 F)hp0 bs tx msg fence first owns ev rec tail:Y7 en bs tx msg fence first owns ->Yn en hp0 ->Yu2 en ev rec tail ->forall a,YfP3 en hp0 bs tx msg owns tail a ->w2n a+8<=w2n hp0.
Proof.
intros Ren H0 Pen a[A|(p&r&b&len&In&Rs&Cw)];[exact(YfOm en hp0 bs tx msg fence first owns Ren H0 a A)|].
pose proof Pen as(_&TlE&_).
destruct(YIc en p r b len a(Yfi en p r(TlE p r In))Rs Cw)as(h&Hh&Lo&Hi).
unfold Yn in H0;rewrite H0 in Hh;injection Hh as<-;exact Lo.
Qed.
  Definition YfP6 {F}(en s:state 64 F)ev rec tab hp0 bs tx msg owns tail a:=Yy3 s tab ev a \/(exists off,off<64/\a=(rec+n2w off)%w) \/YfP3 en hp0 bs tx msg owns tail a \/w2n ev<=w2n a.
Lemma YfP7 {F}(en s:state 64 F)ev rec tail hp0 bs tx msg fence first owns tab:YH ev ->scratchStart<=w2n rec ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->Yu2 en ev rec tail ->YcF s ev rec ->Yl s ev 136=panSem.Word tab ->YfP4 en s ev hp0 bs tx msg owns tail ->Yjl s ev(YfP6 en s ev rec tab hp0 bs tx msg owns tail).
Proof.
intros Fe Rlo Ren H0 Pen Pk T Apart.
pose proof Ren as(h0&_&_&_&H0' &_&Hi0&_).
unfold Yn in H0,H0';rewrite H0 in H0';injection H0' as<-.
change(w2n Yy)with scratchStart in Hi0.
pose proof(YfP5 en hp0 bs tx msg fence first owns ev rec tail Ren H0 Pen)as Below.
destruct Pk as(tab0&keys&nodes&ord&cap&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
rewrite T in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yo;change(dimword 64)with 18446744073709551616 in*;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply Yo;cbn in I;change(dimword 64)with 18446744073709551616 in*;intuition lia).
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Hd|Sd].
- destruct(Apart l data count c L88 Words Span Hd)as(DEnd&DSep).
intros a X W;destruct W as[(i&Ii& ->)|(Dlo&Dhi)];destruct X as[D|[(off&Off&E)|[Hf|Hev]]].
+exact(Disj _ D(or_introl(ex_intro _ i(conj Ii eq_refl)))).
+apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
+pose proof(Below _ Hf)as B;rewrite Lo in B by assumption;lia.
+rewrite Lo in Hev by assumption;cbn in Ii;intuition lia.
+exact(Disj a D(or_intror(conj Dlo Dhi))).
+subst a;rewrite Ro in*by assumption;lia.
+destruct(DSep a Hf)as[X|X];lia.
+lia.
- assert(Small:c<dimword 64)by lia.
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1&_).
pose proof(S1 Sd)as Td.
intros a X W;destruct W as[(i&Ii& ->)|(Dlo&Dhi)];destruct X as[D|[(off&Off&E)|[Hf|Hev]]].
+exact(Disj _ D(or_introl(ex_intro _ i(conj Ii eq_refl)))).
+apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
+pose proof(Below _ Hf)as B;rewrite Lo in B by assumption;lia.
+rewrite Lo in Hev by assumption;cbn in Ii;intuition lia.
+exact(Disj a D(or_intror(conj Dlo Dhi))).
+subst a;rewrite Ro in*by assumption;lia.
+pose proof(Below _ Hf);lia.
+lia.
Qed.
Import Qhz QdS Qar QbE QdU QAt QVr.
Local Opaque Yi guestAst evaluate.
  Lemma YfP8 {F}(en s t:state 64 F)root stack ev rec tail l hp0 bs tx msg fence first owns entry cursor rv:nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->Yu2 en ev rec tail ->mapped s ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yn s cursor ->w2n hp0<=w2n cursor ->w2n cursor<=w2n Yy ->aligned 3 cursor ->xinv ev rec tail l s ->Yae s ev ->YZ s ->YfOu en s hp0 bs tx msg owns((ev,rec)::tail) ->YfP4 en s ev hp0 bs tx msg owns tail ->evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) -> (forall a,(exists off,off<64/\a=(rec+n2w off)%w) \/w2n ev<=w2n a ->memory t a=memory s a) /\ xinv ev rec tail l t/\Yae t ev/\YZ t/\YfOu en t hp0 bs tx msg owns((ev,rec)::tail) /\ (forall k,List.In k YfP1 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\memaddrs t=memaddrs s/\be t=be s/\ exists stop,Yn t stop/\aligned 3 stop/\w2n cursor<=w2n stop<=w2n Yy.
Proof.
intros N Ren H0 Pen M E Log Hc Hge Lim Ac(Sx&Px&Plx&L88)Bf Ba(Fz&Ff)Apart Run.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcS s ev rec Sx)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act&Tl&Asep).
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
pose proof Order as(O1&O2&O3&O4&O5).
pose proof Ren as(h0&_&_&_&H0' &_&Hi0&_).
unfold Yn in H0,H0';rewrite H0 in H0';injection H0' as<-.
change(w2n Yy)with scratchStart in Hi0,Lim.
pose proof(YfP5 en hp0 bs tx msg fence first owns ev rec tail Ren H0 Pen)as Below.
set(P:=YfP6 en s ev rec tab hp0 bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off&O& ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(Y7J s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:Yjl s ev P)by exact(YfP7 en s ev rec tail hp0 bs tx msg fence first owns tab Fe Rlo Ren H0 Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n Yy)in Lim.
destruct(Yf84 s t ev entry cursor rv P M Fe Hc Lim Band P88 Hbig E Log Run)as(_&Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall k,List.In k YfP1 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(YfP2 s t _ k(proj1 M)I Run)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
  assert(Al0:YaK(w2n cursor)(globals s))by(exists cursor;split;[exact Hc|lia]).
destruct(Yf8L(w2n cursor)s t _ M Al0 Run Logic.I)as(stop&Hst&Lo1&Hi1).
destruct Own as(l0&data&count&c&L0&Words&Sl&Lp&Pos&Fit&Span&_).
assert(Fls:YHm s ev l0 cursor(fun _=>False)).
{ exists data,count,c;split;[exact Hc|split;[change scratchStart with(w2n Yy);exact Lim|split;[exact Words|split;[exact Pos|split;[exact Fit|split;[exact Sl|split;[exact Lp|split;[exact Span|intros a[]]]]]]]]]. }
destruct(YfBs s t ev entry l0 cursor rv(fun _=>False)M ltac:(change scratchEnd with 2965299200;lia)E Log L0 Fls Run)as(stop' &Fl' &_&_&Alg&_).
pose proof Fl' as(d' &n' &c' &Hst' &_).
unfold Yn in Hst';rewrite Hst in Hst';injection Hst' as<-.
pose proof(Alg Ac)as Ast.
assert(Grow:forall low,YaK low(globals s) ->YaK low(globals t)).
{ intros low(h&Hh&L1&U1);exists stop;split;[exact Hst|unfold Yn in Hc;rewrite Hc in Hh;injection Hh as<-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,Yl s pp 136=panSem.Word tp ->memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as<-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(Ymd _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(Yfi s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_&Oq&_&Rq&_).
rewrite T in Q136;injection Q136 as<-.
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roofq&_);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite Yo by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[intros a[A|A];[apply Keep;right;left;exact A|exact(Kev a A)]|].
split;[split;[|split;[split;[|split]|split]]|].
- apply(YfP0 s t ev rec Fe Gap);[intros k I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact(Yf8V s t ev rec entry cursor rv Act M Fe Hc Lim E Log Run).
- intros pp q I;apply(Yop s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(Ymd _ _ _ _ _ N pp q I)as(Above&Frq).
destruct(YTf s ev rec tail Px)as(hps&Hps).
pose proof(Yfi s pp q(Tl pp q I))as(tq0&ok0&on0&oo0&oc0&sz0&st0&Q0&_&Oq0&_&Rq0&_).
pose proof Oq0 as(Q01&Q02&Q03&Q04&Q05).
pose proof Hps as Hq;unfold Yn in Hq,Hc;rewrite Hc in Hq;injection Hq as<-.
destruct(YzP s pp q cursor a(Yfi s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+destruct(YK6 s pp q cursor a(Yfi s pp q(Tl pp q I))Frq Hps A X)as(b&len&Rs&Cw).
pose proof(Tl pp q I)as(tq&ok&on&oo&oc&sz&st&Q136&_).
pose proof Pen as(_&TlE&_).
pose proof(TlE pp q I)as(te&ke&ne&oe&ce&se&ste&QE&_).
destruct(Ff pp q(or_intror I)te QE)as(K136&Kh).
apply Keep;right;right;left;right;exists pp,q,b,len;split;[exact I|split;[|exact Cw]].
apply(YCc en s pp te b len QE K136 Kh Rs).
+apply Kev;lia.
+apply Kev;pose proof Frq as(Fq&Rq' &_);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Kev;pose proof Frq as(Fq&Rq' &_);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:Yl s ev 136=panSem.Word tb)by(unfold Yl in*;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as<-.
assert(Hdr:forall i,i<88 ->Yl t tab i=Yl s tab i).
{ intros i I0;unfold Yl;apply Keep;left;right;right;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Yf8U s t tab sd a Hdr).
assert(T8:Yl s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(Yfi s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136&Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(YCc s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold Yl in*;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold Yl in*;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split;[apply(Yjs s t ev);[apply Kg;cbn;tauto|intros i I;unfold Yl;apply Kev;unfold YnG in I;rewrite Off by lia;lia|exact Bf]|].
split.
+destruct Ba as(hb&fb&sb& (Hb&Fb&Sb) & (A1&A2&A3&A4&A5&A6&A7&A8)).
rewrite Hc in Hb;injection Hb as<-.
exists stop,fb,sb;split;[split;[exact Hst|split;[rewrite Kg by(cbn;tauto);exact Fb|rewrite Kg by(cbn;tauto);exact Sb]]|].
change(w2n Yy)with scratchStart in Hi1;repeat split;try lia;assumption.
+split;[split;[intros a A;rewrite Keep by(right;right;left;left;exact A);exact(Fz a A)|]|].
*intros pp q I tp T;destruct(Ff pp q I tp T)as(K136&Kh).
assert(Ts:Yl s pp 136=panSem.Word tp)by(unfold Yl in*;rewrite K136;exact T).
destruct(Kfive pp q I tp Ts)as(J136&Jh).
split;[rewrite J136;exact K136|intros i Ii;rewrite Jh by exact Ii;exact(Kh i Ii)].
*split;[exact Kg|split;[exact Dom|split;[exact Be|exists stop;split;[exact Hst|split;[exact Ast|lia]]]]].
Qed.
End QbDV.
Module QbDW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import finite_map.
Import QbAr Qa9w Q2l Qs0 Qav Qlo Qb9 QU.
Definition YfP9:=Eval vm_compute in grow_preparation 16(source_callees log_body).
Definition YfPA:=YdB YfP9.
Definition YfPB:YbRU:=FEMPTY|+ (strlit "ntopics",One).
Lemma YfPC:forallb(YaF YfA5 YfPA)(functions guestAst)=true/\ scalar_store_scope YfA5 YfPA YfPB log_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfPD {F}(en st:state 64 F)nt addr rhs:code en=Yi ->Ya en(strlit "ntopics")nt ->reached log_body en(Store addr rhs)st ->YfA5(Store addr rhs)=true ->forall v,eval st rhs=Some v ->exists w,v=ValWord w.
Proof.
intros C Nt R Mark;destruct YfPC as(Closed&Scopes).
apply(YMd _ _ Closed _ _ Scopes en st addr rhs C);[|exact R|exact Mark].
intros k sh Look;unfold YfPB in Look;rewrite FLOOKUP_UPDATE in Look.
destruct(decide _)as[E|N];[subst k;injection Look as<-;unfold YKo,Ya in*;rewrite Nt;reflexivity|discriminate Look].
Qed.
Import QdM.
Import Parameters.
Theorem YfPE {F}(en st z:state 64 F)nt floor off rhs r:code en=Yi ->YaK floor(globals en) ->Ya en(strlit "ntopics")nt ->lreach log_body en(Store(increment(strlit "log")off)rhs)st ->w2n off<=32 ->evaluate(Store(increment(strlit "log")off)rhs,st)=(r,z) ->globals z=globals st/\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory st a.
Proof.
intros C A Nt At Off Run.
assert(Test:YfA5(Store(increment(strlit "log")off)rhs)=true).
{ change((true&& (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Off. }
destruct(YfA7 en st floor _ C A At Test)as(base&Ptr&_).
pose proof(Ybg st _ base off Ptr)as Read.
destruct(YfA9 en st floor off rhs _ C A At Off Read)as(Low&High).
destruct(YNp _ _ st z r _ 8 Read ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Val;destruct(YfPD en st nt _ _ C Nt(Yaa _ _ _ _ At)Test v Val)as(w& ->);cbn;lia)Run)as(G&W).
split;[exact G|intros a Side;apply W;unfold YmA;lia].
Qed.
End QbDW.
Module QbDX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import QbDW QbAr QBj Qav Qb9.
Definition YfPF(p:prog 64):bool:=YfA5 p||match p with|panLang.Call(Some(None,None))f[Var Local k;_;_]=>bool_decide(f=strlit "memcpy") && (bool_decide(k=strlit "log_address") ||bool_decide(k=strlit "data")) |panLang.Call(Some(None,None))f[Var Local k;_]=>bool_decide(f=strlit "u256_to_be32") &&bool_decide(k=strlit "t") |panLang.Call(Some(None,None))f[Var Global k;Var Local l]=>bool_decide(f=strlit "log_append") &&bool_decide(k=strlit "ev") &&bool_decide(l=strlit "log") |_=>false end.
Definition YfPG:=YdB(List.map strlit["stack_pop";"extend_memory_cost1";"charge_gas";"alloc";"extend_memory";"require_not_static";"pc_add"]).
Example log_effects_checked:Yjp YfPF YfPG log_body=true.
Proof. vm_compute;reflexivity. Qed.
Example log_evidence_lexical:forallb(YaF YfPF YfPA)(functions guestAst)=true/\ forallb(YaF(fun _=>false)YfPA)(functions guestAst)=true/\excludes_site(fun _=>false)YfPA log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QTJ QbD QQ QhS QU Qaj Qbn Qaq.
Import panProps.
Import Parameters.
Theorem YfPH {F}(en:state 64 F)nt floor(P:state 64 F->Prop):mapped en ->Ya en(strlit "ntopics")nt ->YaK floor(globals en) -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) -> (forall site f args,YfPG f=true ->YN site f args ->YcR log_body en P site f args) -> (forall target f args x r y,YfPF(panLang.Call target f args)=true ->lreach log_body en(panLang.Call target f args)x ->P x ->evaluate(panLang.Call target f args,x)=(r,y) ->YaZ r ->P y) ->Yej log_body en P log_body.
Proof.
intros M Nt A Same Frame Calls Special.
apply(YBB log_body en P Same YfPG Calls M YfPF);[|exact log_effects_checked].
intros p Hit x r y At Px Run Flow.
destruct log_evidence_lexical as(Closed&Helpers&Root).
pose proof(YNU _ _ _ _ _ _ Closed Helpers Root(proj1 M)At Hit)as Lex.
destruct p;try discriminate Hit;try solve[eapply Special;eassumption].
change(YfA5(Store e e0) ||false=true)%bool in Hit;rewrite Bool.orb_false_r in Hit.
unfold YfA5 in Hit;solve_mark_match Hit;apply andb_true_iff in Hit as(Key&Small).
apply bool_decide_spec in Key;subst;apply N.leb_le in Small.
destruct(YfPE en x y nt floor _ _ r(proj1 M)A Nt Lex Small Run)as(G&W).
apply(Frame x y G);[exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact W|exact Px].
Qed.
End QbDX.
Module QbDY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qey QT QU QaW Qaa QeL Qaq QJ QN SiteTracker.
Open Scope N_scope.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Local Opaque evaluate Yi.
Local Definition YfPI(p:prog 64):bool:=match p with DecCall key One f _ _=>bool_decide(key=strlit "data") &&bool_decide(f=strlit "alloc")|_=>false end.
Definition YfPJ:prog 64:=Eval vm_compute in hd panLang.Skip(collect_sites YfPI log_body).
Definition YfPK(p:prog 64):bool:=match p with|panLang.Call _ f[Var Local key;_;Var Local bytes] =>bool_decide(f=strlit "memcpy") &&bool_decide(key=strlit "data") &&bool_decide(bytes=strlit "n") |_=>false end.
Local Definition YfPL:list(exp 64):= [Var Local(strlit "data");Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 24)]);Var Local(strlit "s")];Var Local(strlit "n")].
Local Example log_data_binding_shape:exists tail,YfPJ=DecCall(strlit "data")One(strlit "alloc")[increment(strlit "n")(n2w 8)] (DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")] (Seq(panLang.Call(Some(None,None))(strlit "memcpy")YfPL)tail)) /\ allcalls(strlit "memcpy")tail=[].
Proof. unfold YfPJ;eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Corollary YfPM:exists tail,YfPJ=DecCall(strlit "data")One(strlit "alloc")[increment(strlit "n")(n2w 8)]tail.
Proof.
destruct log_data_binding_shape as(tail&Binding&_).
eexists;exact Binding.
Qed.
Local Fixpoint log_data_phase(known:bool)(p:prog 64):bool:= (negb(YfPK p) ||known) &&match p with|Seq a b|If _ a b=>log_data_phase known a&&log_data_phase known b|While _ b|Dec _ _ _ b=>log_data_phase known b|DecCall _ _ _ _ b=>log_data_phase(known||YfPI p)b|panLang.Call(Some(_,Some(_,(_,handler))))_ _=>log_data_phase known handler|_=>true end.
Local Example log_data_phase_checked:log_data_phase false log_body=true/\ collect_sites YfPI log_body=[YfPJ].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YfPN {F}(en site:state 64 F)p:lreach log_body en p site ->YfPI p=true ->p=YfPJ.
Proof.
intros At Mark.
assert(Found:forall q,List.In q(collect_sites YfPI p) ->List.In q(collect_sites YfPI log_body)).
{ clear Mark;induction At as[|a s b t Prefix IH Edge];[auto|].
intros q InSite;apply IH;destruct Edge;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
assert(I:List.In p(collect_sites YfPI p)).
{ destruct p;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity. }
specialize(Found p I);rewrite(proj2 log_data_phase_checked)in Found;destruct Found as[<-|[]];reflexivity.
Qed.
Theorem YfPO {F}(en caller:state 64 F)q:lreach log_body en q caller ->YfPK q=true ->exists before,lreach log_body en YfPJ before/\lreach YfPJ before q caller.
Proof.
intros At Copy.
assert(Track:exists known,log_data_phase known q=true/\ (known=true ->exists before,lreach log_body en YfPJ before/\ lreach YfPJ before q caller)).
{ clear Copy;induction At as[|p s q t Prefix(known&Check&Prior)Edge].
- exists false;split;[exact(proj1 log_data_phase_checked)|discriminate].
- pose proof Edge as Forward.
assert(Advance:known=true ->exists before,lreach log_body en YfPJ before/\ lreach YfPJ before q t).
{ intro On;destruct(Prior On)as(before&Bind&Path).
exists before;split;[exact Bind|exact(lrs _ _ _ _ _ _ Path Forward)]. }
destruct Edge;cbn[log_data_phase]in Check;apply andb_true_iff in Check as[Watch LocalCheck].
+exists known;exact(conj LocalCheck Advance).
+exists known;exact(conj(proj1(proj1(andb_true_iff _ _)LocalCheck))Advance).
+exists known;exact(conj(proj2(proj1(andb_true_iff _ _)LocalCheck))Advance).
+exists known;apply andb_true_iff in LocalCheck as(L&R).
destruct(negb(bool_decide(w=n2w 0)))in*;[exact(conj L Advance)|exact(conj R Advance)].
+exists known;exact(conj LocalCheck Advance).
+exists known;split;[cbn[log_data_phase];now rewrite Watch,LocalCheck|exact Advance].
+exists known;exact(conj LocalCheck Advance).
+exists(known||YfPI(DecCall key sh f args q));split;[exact LocalCheck|].
intro Which;apply orb_true_iff in Which as[On|Binding].
*exact(Advance On).
*pose proof(YfPN en s _ Prefix Binding)as Exact.
rewrite Exact in Prefix,Forward.
exists s;split;[exact Prefix|exact(lrs _ _ _ _ _ _(lr0 _ _)Forward)]. }
destruct Track as(known&Check&Origin).
destruct q;cbn[log_data_phase]in Check;apply andb_true_iff in Check as[Need _];rewrite Copy in Need;exact(Origin Need).
Qed.
Import Qaek.
Theorem YfPP {F}(en caller:state 64 F)q args(lower:N):code en=Yi -> (forall before,lreach log_body en YfPJ before ->exists n,Ya before(strlit "n")n/\w2n n<=25000000) -> (forall before,lreach log_body en YfPJ before ->exists hp,FLOOKUP(globals before)(strlit "heap_ptr")=Some(ValWord hp) /\lower<=w2n hp<=scratchStart) ->lreach log_body en q caller ->YfPK q=true ->YN q(strlit "memcpy")args ->forall dst src size,extra.OPT_MMAP(eval caller)args=Some[ValWord dst;ValWord src;ValWord size] ->lower<=w2n dst/\w2n dst+w2n size<=scratchStart.
Proof.
intros Code Paid Heap At Copy Here.
destruct(YfPO en caller q At Copy)as(before&Bind&Path).
destruct(Paid before Bind)as(n&Bytes&Limit).
pose proof(Heap before Bind)as Ceiling.
pose proof(Ydb _ _ _ _ Code Bind)as CodeBefore.
destruct log_data_binding_shape as(tail&Clause&Last).
rewrite Clause in Path.
destruct(Yl9 _ _ _ _ _ _ _ _ Path)as[(-> &_)|(body&ls&rt&value&last&Enter&Run&_&Route)];[notsite Here|].
pose proof(Ybg before _ _(n2w 8)Bytes)as Read.
pose proof(Yo n 8 ltac:(change(dimword 64)with 18446744073709551616;lia))as Add.
assert(Operands:extra.OPT_MMAP(eval before)[increment(strlit "n")(n2w 8)]=Some[ValWord(n+n2w 8)%w])by(cbn[extra.OPT_MMAP];now rewrite Read).
destruct(YdNn before last _ body ls rt(n+n2w 8)%w value lower CodeBefore Enter Operands Ceiling Run)as(dst& -> &Lower&Room).
set(one:=set_var _ _ _)in Route.
assert(KeepN:Ya one(strlit "n")n)by(unfold one,Ya;rewrite Yks by discriminate;exact Bytes).
assert(Own:Ya one(strlit "data")dst)by(unfold one;exact(YqD _ _ _ _)).
destruct(Yl9 _ _ _ _ _ _ _ _ Route)as[(-> &_)|(b&loc&sh&v&z&_&_&_&R)];[notsite Here|].
set(ready:=set_var _ _ _)in R.
destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[Left|(mid&_&Right)]];[notsite Here| |].
2:{ pose proof(Yf2 _ _ _ _ _ _ Right Here)as Impossible;now rewrite Last in Impossible. }
apply YFA in Left;destruct Left as(-> & ->).
cbn[YN]in Here;destruct Here as[_ P];subst args.
assert(N:Ya ready(strlit "n")n)by(unfold ready,Ya;rewrite Yks by discriminate;exact KeepN).
assert(Destination:Ya ready(strlit "data")dst)by(unfold ready,Ya;rewrite Yks by discriminate;exact Own).
intros out src size EvalArgs;cbn[YfPL extra.OPT_MMAP]in EvalArgs.
change(eval ready(Var Local(strlit "data")))with(FLOOKUP(locals ready)(strlit "data"))in EvalArgs.
change(eval ready(Var Local(strlit "n")))with(FLOOKUP(locals ready)(strlit "n"))in EvalArgs.
rewrite N,Destination in EvalArgs.
lazymatch type of EvalArgs with context[eval ready ?e]=>destruct(eval ready e)in EvalArgs end;try discriminate EvalArgs.
injection EvalArgs as<- _<-;rewrite Add in Room;lia.
Qed.
End QbDY.
Module QbDZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import backend_common.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qa1 Qa1T Q3S.
Open Scope N_scope.
Local Opaque evaluate.
Definition Y4r(a b:word 64):word 64*word 64:=let alo:=(a&&n2w 4294967295)%w in let ahi:=word_lsr a 32 in let blo:=(b&&n2w 4294967295)%w in let bhi:=word_lsr b 32 in let middle:=word_add_carry(alo*bhi)%w(ahi*blo)%w(n2w 0)in let low:=word_add_carry(alo*blo)%w(word_lsl(fst middle)32)(n2w 0)in(fst low,(ahi*bhi+(word_lsr(fst middle)32+(word_lsl(snd middle)32+(snd low+n2w 0))))%w).
Theorem YfPQ {F}(s t:state 64 F)a b value:Ya s(strlit "a")a ->Ya s(strlit "b")b ->evaluate(Yh guestFn_mul64x64,s)=(Some(panSem.Return value),t) ->value=panSem.RStruct[ValWord(fst(Y4r a b));ValWord(snd(Y4r a b))].
Proof.
intros A B Run;unfold Yh in Run;cbn[guestFn_mul64x64 body]in Run;unfold Ya in A,B.
repeat lazymatch type of Run with|evaluate(Dec _ _ _ _,_)=_=>let Read:=fresh "Read" in let v:=fresh "v" in let u:=fresh "u" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Rest&_);clear Run;rename Rest into Run;YaJM Read A B;injection Read as<- |evaluate(Seq(Primitive _ _ _)_,_)=_=>let Args:=fresh "Args" in let vs:=fresh "vs" in let v:=fresh "v" in destruct(YaJJ _ _ _ _ _ _ _ Run)as(vs&v&Args&Op&Rest);clear Run;rename Rest into Run;YaJM Args A B;injection Args as<-;injection Op as<- end.
apply YaJB in Run;YaJM Run A B;injection Run as<-;reflexivity.
Qed.
Local Lemma YfPR(a b:word 64):w2n(fst(word_add_carry a b(n2w 0)))+dimword 64*w2n(snd(word_add_carry a b(n2w 0)))=w2n a+w2n b.
Proof.
pose proof(w2n_lt a)as A;pose proof(w2n_lt b)as B.
unfold word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
rewrite N.add_0_r;destruct(N.leb_spec(dimword 64)(w2n a+w2n b));cbn[fst snd].
- rewrite w2n_n2w,mod_range by lia.
change(w2n(n2w 1:word 64))with 1;lia.
- rewrite w2n_n2w,N.mod_small by lia.
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
Local Lemma YfPS(a:word 64):word_add_carry a(n2w 0)(n2w 0)=(a,n2w 0).
Proof.
unfold word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r,n2w_w2n.
destruct(N.leb_spec(dimword 64)(w2n a));[pose proof(w2n_lt a);lia|reflexivity].
Qed.
Local Lemma YfPT(x:word 64):w2n(word_lsl x 32)=4294967296*(w2n x mod 4294967296).
Proof.
change(w2n(n2w(w2n x*4294967296):word 64)=4294967296*(w2n x mod 4294967296)).
rewrite w2n_n2w;change(dimword 64)with(4294967296*4294967296).
pose proof(N.div_mod(w2n x)4294967296 ltac:(discriminate))as Split.
pose proof(N.mod_lt(w2n x)4294967296 ltac:(discriminate))as Bound.
replace(w2n x*4294967296)with(4294967296*(w2n x mod 4294967296)+(w2n x/4294967296)*(4294967296*4294967296))by lia.
rewrite N.Div0.mod_add,N.mod_small by lia;reflexivity.
Qed.
Theorem YfPU(w:word 64):w2n(fst(Y4r(n2w 8)w))+dimword 64*w2n(snd(Y4r(n2w 8)w))=8*w2n w.
Proof.
set(upper:=word_lsr w 32);set(lower:=(w&&n2w 4294967295)%w).
set(high:=(n2w 8*upper)%w);set(low:=(n2w 8*lower)%w).
assert(U:w2n upper=w2n w/4294967296)by(unfold upper;rewrite w2n_lsr;reflexivity).
assert(L:w2n lower=w2n w mod 4294967296).
{ unfold lower,word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,w2n_n2w;change(2^32)with 4294967296.
pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate));change(dimword 64)with 18446744073709551616;apply N.mod_small;lia. }
assert(W:w2n w=4294967296*w2n upper+w2n lower)by(rewrite U,L;apply N.div_mod;discriminate).
pose proof(w2n_lt w)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate))as Residue.
assert(H:w2n high=8*w2n upper).
{ unfold high,word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity. }
assert(P:w2n low=8*w2n lower).
{ unfold low,word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity. }
unfold Y4r.
change((n2w 8&&n2w 4294967295)%w:word 64)with(n2w 8:word 64).
change(word_lsr(n2w 8:word 64)32)with(n2w 0:word 64).
fold lower upper low high;rewrite !YaJK,YfPS.
cbn[fst snd].
set(last:=word_add_carry low(word_lsl high 32)(n2w 0)).
change(word_lsl(n2w 0:word 64)32)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0),(proj2 WORD_ADD_0),(proj2 WORD_ADD_0).
pose proof(YfPR low(word_lsl high 32))as Carry;fold last in Carry.
rewrite YfPT,P in Carry.
assert(Shift:w2n(word_lsr high 32)=w2n high/4294967296)by(rewrite w2n_lsr;reflexivity).
pose proof(N.div_mod(w2n high)4294967296 ltac:(discriminate))as Parts.
assert(Bit:w2n(snd last)<=1).
{ unfold last,word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
cbn[snd];destruct(_<=? _);[change(1<=1)|change(0<=1)];lia. }
unfold word_add;rewrite w2n_n2w,Shift;change(dimword 64)with 18446744073709551616 in*.
rewrite N.mod_small by lia;lia.
Qed.
Corollary YfPV(w:word 64):snd(Y4r(n2w 8)w)=n2w 0 ->w2n(fst(Y4r(n2w 8)w))=8*w2n w.
Proof.
intro Zero;pose proof(YfPU w)as Product;rewrite Zero in Product.
change(w2n(n2w 0:word 64))with 0 in Product;now rewrite N.mul_0_r,N.add_0_r in Product.
Qed.
End QbDZ.
Module QbDa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qj4 QU Qwv QbDZ QvJ Qvp QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example add_sat_decl:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YfPW {F}(s t:state 64 F)bytes initial fee:code s=Yi ->Ya s(strlit "cost")initial ->FLOOKUP(locals s)(strlit "dc")=Some(panSem.RStruct[ValWord(fst(Y4r(n2w 8)bytes));ValWord(snd(Y4r(n2w 8)bytes))]) ->evaluate(YaeA,s)=(None,t) ->Ya t(strlit "cost")fee ->w2n fee<=200000000 ->w2n fee=w2n initial+8*w2n bytes/\w2n bytes<=25000000.
Proof.
intros Code Initial Dc Run Final Limit.
set(low:=fst(Y4r(n2w 8)bytes))in*;set(high:=snd(Y4r(n2w 8)bytes))in*.
rewrite evaluate_eqn in Run;cbn[YaeA evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g] =>assert(Test:eval s g=Some(ValWord(if bool_decide(high=n2w 0)then n2w 0 else n2w 1)))end.
{ cbn[eval];rewrite Dc.
change(Some(ValWord(if negb(bool_decide(high=n2w 0))then n2w 1 else n2w 0):panSem.v 64)=Some(ValWord(if bool_decide(high=n2w 0)then n2w 0 else n2w 1):panSem.v 64));destruct(bool_decide(high=n2w 0));reflexivity. }
rewrite Test in Run;destruct(bool_decide(high=n2w 0))eqn:High.
2:{ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
unfold Ya in Final;cbn[set_kvar set_var set_locals locals]in Final.
rewrite FLOOKUP_UPDATE in Final;destruct(decide(strlit "cost"=strlit "cost"));[|contradiction].
injection Final as<-;change(18446744073709551615<=200000000)in Limit;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run.
cbn iota in Run.
destruct(YaMW _ _ _ _ _ Run)as(vs&body&ls&sh&value&mid&Args&Lookup&Add&Loc).
cbn[extra.OPT_MMAP]in Args.
assert(Arg:eval s(RField 0(Var Local(strlit "dc")))=Some(ValWord low))by(cbn[eval];rewrite Dc;reflexivity).
change(eval s(Var Local(strlit "cost")))with(FLOOKUP(locals s)(strlit "cost"))in Args.
rewrite Initial,Arg in Args;injection Args as<-.
unfold Ya in Final;rewrite Loc,FLOOKUP_UPDATE in Final.
destruct(decide(strlit "cost"=strlit "cost"));[|contradiction].
injection Final as ->.
unfold lookup_code in Lookup;rewrite Code,add_sat_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
assert(Start:Ya(set_locals(FEMPTY|+ (strlit "a",ValWord initial) |+ (strlit "b",ValWord low)) (dec_clock s))(strlit "a")initial).
{ unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Finite:ValWord fee<>ValWord YjW).
{ intros Eq;injection Eq as ->;change(18446744073709551615<=200000000)in Limit;lia. }
destruct(Y8w _ mid initial low(ValWord fee)Start eq_refl Add Finite)as(sum&Same&Exact).
injection Same as<-.
apply bool_decide_spec in High.
pose proof(YfPV bytes High)as Data.
unfold low in Exact;rewrite Data in Exact;lia.
Qed.
End QbDa.
Module QbDb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qey QqD QZ QT QU Qi7 Qao Qam QcV Qwv QbDa QbDZ QQ Qbm QeL QbL Qaj Qaq QJ Qbk QN SiteTracker Qc2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YfPX:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[Var Local(strlit "cost")].
Local Example log_charging_decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)).
Proof. vm_compute;reflexivity. Qed.
Local Lemma YfPY {F}(s t:state 64 F)root q args:allcalls(strlit "alloc")root=[] ->lreach root s q t ->YN q(strlit "alloc")args ->False.
Proof.
intros Absent At Here;pose proof(Yf2 _ _ _ _ _ _ At Here)as Present;now rewrite Absent in Present.
Qed.
Local Lemma YfPZ {F}(s t:state 64 F):code s=Yi ->evaluate(YaeA,s)=(None,t) ->Yx t=Yx s.
Proof.
intros Code Run;rewrite evaluate_eqn in Run;cbn[YaeA evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-;reflexivity|discriminate Run].
- destruct(Ydi s t(Some(strlit "cost"))(strlit "add_sat")_ Run)as(body&ls&rt&value&last&Enter&Add&Frame&_).
destruct(YAn s last(strlit "add_sat")_ body ls rt _ ltac:(vm_compute;reflexivity)Code Enter Add)as(Memory&Globals).
pose proof(f_equal(@Yx F)Frame)as Same.
change(Yx t=Yx last)in Same.
unfold Yx in*;now rewrite Same,Memory,Globals.
Qed.
Theorem YfPa {F}(en caller:state 64 F)q args ev gas n:mapped en ->YH ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 64=panSem.Word gas ->w2n gas<=200000000 ->Ya en(strlit "n")n ->FLOOKUP(locals en)(strlit "dc")=Some(panSem.RStruct[ValWord(fst(Y4r(n2w 8)n));ValWord(snd(Y4r(n2w 8)n))]) ->lreach(YaeB YaeC)en q caller ->YN q(strlit "alloc")args ->Ya caller(strlit "n")n/\w2n n<=25000000.
Proof.
intros Map Record Ev Gas Bound NBytes Dc At Here.
unfold YaeB in At.
destruct(Yl9 _ _ _ _ _ _ _ _ At)as[(-> &_)|(b1&ls1&rt1&val&z1&Enter1&Add&Shape&Tail)];[notsite Here|].
destruct(YfD val Shape)as(initial& ->).
pose proof(YAn en z1(strlit "add_sat")_ b1 ls1 rt1 _ ltac:(vm_compute;reflexivity) (proj1 Map)Enter1 Add)as(Mem1&Globals1).
set(beg:=set_var(strlit "cost")(ValWord initial)(set_locals(locals en)z1))in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[During|(priced&Dynamic&AfterFee)]].
{ contradiction. }
{ exact(False_rect _(YfPY _ _ YaeA q args eq_refl During Here)). }
assert(CodeBeg:code beg=Yi).
{ unfold beg;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Add);exact(proj1 Map). }
pose proof(YfPZ beg priced CodeBeg Dynamic)as Keep.
assert(PriceCode:code priced=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Dynamic);exact CodeBeg).
assert(PriceMap:mapped priced).
{ assert(MapBeg:mapped beg)by exact(YI _ _ _ _ Add Map).
exact(YI _ _ _ _ Dynamic MapBeg). }
change(lreach(Seq YfPX YaeC)priced q caller)in AfterFee.
destruct(lreach_seq _ _ _ _ _ AfterFee)as[(-> &_)|[During|(paid&Pay&AfterPay)]].
{ contradiction. }
{ exact(False_rect _(YfPY _ _ YfPX q args eq_refl During Here)). }
destruct(call_none _ _ _ _ Pay)as(body&ls&rt&value&last&Enter&Charge& ->).
destruct(Ydv priced(strlit "charge_gas")[Var Local(strlit "cost")]body ls rt _ _ _ 0%nat(strlit "amount")(Var Local(strlit "cost"))PriceCode Enter log_charging_decl eq_refl eq_refl)as(fee& -> &LocalCost&Amount).
set(ready:=set_locals ls(dec_clock priced))in*.
assert(Active:FLOOKUP(globals ready)(strlit "ev")=Some(ValWord ev)).
{ change(FLOOKUP(globals priced)(strlit "ev")=Some(ValWord ev)).
rewrite(f_equal snd Keep:globals priced=globals beg);unfold beg;cbn[globals set_var set_locals];now rewrite Globals1. }
assert(Reading:eval ready(Ybb(strlit "ev")64)=Some(ValWord gas)).
{ apply(Ye4 ready ev 64 gas Active).
- exact(Ycn ready ev 64 PriceMap Record ltac:(lia)eq_refl).
- unfold Yl,ready;cbn[memory set_locals dec_clock set_clock].
rewrite(f_equal fst Keep:memory priced=memory beg);unfold beg;cbn[memory set_var set_locals];now rewrite Mem1. }
destruct(YX2 ready last ev gas fee value Active Amount Reading Charge)as(gas_after&_&Debit).
assert(BegCost:Ya beg(strlit "cost")initial)by(unfold beg;exact(YqD _ _ _ _)).
assert(BegProduct:FLOOKUP(locals beg)(strlit "dc")=Some(panSem.RStruct[ValWord(fst(Y4r(n2w 8)n));ValWord(snd(Y4r(n2w 8)n))])).
{ unfold beg;rewrite Yks by discriminate;exact Dc. }
split.
- unfold Ya in*.
rewrite(Yjq(strlit "n")YaeC _ q caller ltac:(vm_compute;reflexivity)AfterPay).
change(FLOOKUP(locals priced)(strlit "n")=Some(ValWord n)).
pose proof(YeN(strlit "n")(YaeA,beg)ltac:(vm_compute;reflexivity)None priced Dynamic(or_introl eq_refl))as Preserved.
cbn[snd]in Preserved;rewrite Preserved;unfold beg;rewrite Yks by discriminate;exact NBytes.
- exact(proj2(YfPW beg priced n initial fee CodeBeg BegCost BegProduct Dynamic LocalCost ltac:(lia))).
Qed.
End QbDb.
Module QbDc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc Qey QZ QT QU Qao QbDb QbDZ QQ QeL QbL Qaq QJ QN SiteTracker Qa1T.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Local Definition YfPb {F}(s:state 64 F)ev gas:Prop:=mapped s/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yl s ev 64=panSem.Word gas.
Local Lemma YfPc {F}(s z:state 64 F)ev gas sp k value body ls rt:YfPb s ev gas ->YH ev ->Yl s ev 16=panSem.Word sp ->QJ.entry_call s(strlit "stack_pop")[]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->let next:=set_var k value(set_locals(locals s)z)in YfPb next ev gas/\Yl next ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros(Map&Ev&Gas)Record Stack Enter Run next.
destruct(YdMy s z ev sp body ls rt value Map Record Ev Stack Enter Run)as(Globals&Cells&SP).
split;[|exact SP].
split;[exact(YI _ _ _ _ Run Map)|split;[cbn[next set_var set_locals globals];now rewrite Globals|]].
unfold Yl,next;cbn[memory set_var set_locals];rewrite Cells.
- exact Gas.
- intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq.
Qed.
Local Lemma YfPd {F}(s z:state 64 F)ev gas k value f args body ls rt:YfPb s ev gas ->arithmetic_reader 5 f=true ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->YfPb(set_var k value(set_locals(locals s)z))ev gas.
Proof.
intros(Map&Ev&Gas)Check Enter Run.
destruct(YAn s z f args body ls rt _ Check(proj1 Map)Enter Run)as(Mem&Globals).
split;[exact(YI _ _ _ _ Run Map)|split].
- cbn[globals set_var set_locals];now rewrite Globals.
- unfold Yl;cbn[memory set_var set_locals];now rewrite Mem.
Qed.
Theorem YfPe {F}(en caller:state 64 F)q args ev gas sp:mapped en ->YH ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 16=panSem.Word sp ->Yl en ev 64=panSem.Word gas ->w2n gas<=200000000 ->lreach log_body en q caller ->YN q(strlit "alloc")args ->exists n,Ya caller(strlit "n")n/\w2n n<=25000000.
Proof.
intros Map Record Ev SP Gas Bound At Here.
pose proof(conj Map(conj Ev Gas):YfPb en ev gas)as Frame.
cbn[Yh guestFn_op_log body]in At.
destruct(Yl9 _ _ _ _ _ _ _ _ At)as[(-> &_)|(b1&ls1&rt1&v1&z1&Enter1&Run1&_&Route1)];[notsite Here|].
destruct(YfPc en z1 ev gas sp(strlit "start")v1 b1 ls1 rt1 Frame Record SP Enter1 Run1)as(F1&SP1).
set(s1:=set_var _ _ _)in Route1,F1,SP1.
destruct(Yl9 _ _ _ _ _ _ _ _ Route1)as[(-> &_)|(b2&ls2&rt2&v2&z2&Enter2&Run2&_&Route2)];[notsite Here|].
destruct(YfPc s1 z2 ev gas _(strlit "size")v2 b2 ls2 rt2 F1 Record SP1 Enter2 Run2)as(F2&_).
set(s2:=set_var _ _ _)in Route2,F2.
destruct(lreach_seq _ _ _ _ _ Route2)as[(-> &_)|[Guard|(s3&Guard&Route3)]];[notsite Here| |].
{ pose proof(Yf2 _ _ _ _ _ _ Guard Here)as Impossible;vm_compute in Impossible;contradiction. }
pose proof(YdMz _ _ _ s2 s3 Guard)as ->.
destruct(Yl9 _ _ _ _ _ _ _ _ Route3)as[(-> &_)|(b3&ls3&rt3&v3&z3&Enter3&Run3&Sh3&Route4)];[notsite Here|].
destruct(YfD v3 Sh3)as(n& ->).
pose proof(YfPd s2 z3 ev gas(strlit "n")(ValWord n)(strlit "sat_word")_ b3 ls3 rt3 F2 ltac:(vm_compute;reflexivity)Enter3 Run3)as F3.
set(s4:=set_var _ _ _)in Route4,F3.
destruct(Yl9 _ _ _ _ _ _ _ _ Route4)as[(-> &_)|(b4&ls4&rt4&v4&z4&Enter4&Run4&_&Route5)];[notsite Here|].
pose proof(YfPd s4 z4 ev gas(strlit "x")v4(strlit "extend_memory_cost1")_ b4 ls4 rt4 F3 ltac:(vm_compute;reflexivity)Enter4 Run4)as F4.
set(s5:=set_var _ _ _)in Route5,F4.
assert(N5:Ya s5(strlit "n")n).
{ unfold s5,Ya;rewrite Yks by discriminate;unfold s4;exact(YqD _ _ _ _). }
destruct(Yl9 _ _ _ _ _ _ _ _ Route5)as[(-> &_)|(b5&ls5&rt5&v5&z5&Enter5&Run5&Shape5&FeeRoute)];[notsite Here|].
pose proof(YfPd s5 z5 ev gas(strlit "dc")v5(strlit "mul64x64")_ b5 ls5 rt5 F4 ltac:(vm_compute;reflexivity)Enter5 Run5)as F5.
destruct(Yoy s5 _ _ b5 ls5 rt5 _ _ _[ValWord(n2w 8:word 64);ValWord n] (proj1(proj1 F4))YaJN Enter5 ltac:(cbn[extra.OPT_MMAP eval];rewrite N5;reflexivity))as(-> & ->).
lazymatch type of Run5 with evaluate(_,?state)=_=>set(entry:=state)in Run5 end.
assert(Eight:Ya entry(strlit "a")(n2w 8)).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Bytes:Ya entry(strlit "b")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
pose proof(YfPQ entry z5(n2w 8)n v5 Eight Bytes Run5)as ->.
set(s6:=set_var _ _ _)in FeeRoute,F5.
assert(N6:Ya s6(strlit "n")n)by(unfold s6,Ya;rewrite Yks by discriminate;exact N5).
destruct F5 as(Map6&Ev6&Gas6).
exists n.
refine(YfPa s6 caller q args ev gas n Map6 Record Ev6 Gas6 Bound N6 _ FeeRoute Here).
unfold s6;exact(YqD _ _ _ _).
Qed.
End QbDc.
Module QbDd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import Qc7 Qaq QbAr QbDY QQ QbDc QwC Qao QaG QZ Qut.
Import Parameters.
Theorem YfPf {F}(en caller:state 64 F)q args ev gas height floor:mapped en ->YH ev ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->YaK floor(globals en) ->lreach log_body en q caller ->YfPK q=true ->YN q(strlit "memcpy")args ->forall dst src n,extra.OPT_MMAP(eval caller)args=Some[ValWord dst;ValWord src;ValWord n] ->floor<=w2n dst/\w2n dst+w2n n<=scratchStart.
Proof.
intros M Fr Ev H G Gas Floor At Site Here;apply(YfPP en caller q args floor(proj1 M));try assumption.
- intros before Bind;destruct YfPM as(tail&E).
refine(YfPe en before YfPJ _ ev gas height M Fr Ev H G Gas Bind _);rewrite E;split;reflexivity.
- intros before Bind;apply(YfA3 en before floor _(proj1 M)Floor(Yaa _ _ _ _ Bind)).
destruct YfPM as(tail& ->);reflexivity.
Qed.
Import Qey.
Theorem YfPg {F}(en caller:state 64 F)args ev gas height floor addr:mapped en ->YH ev ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->YaK floor(globals en) ->lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")args)caller ->w2n addr+8<=floor \/scratchStart<=w2n addr ->YdMr caller args addr.
Proof.
intros M Fr Ev H G Gas Floor At Side dst src n Args.
pose proof(Yf2 _ _ _ _ _ _ At(conj eq_refl eq_refl))as Sites.
assert(Window:floor<=w2n dst/\w2n dst+w2n n<=scratchStart).
{ cbv[log_body Yh guestFn_op_log allcalls]in Sites;cbn in Sites.
destruct Sites as[<-|[<-|[]]].
- exact(YfAA en caller floor _ dst src n(proj1 M)Floor At Args).
- exact(YfPf en caller _ _ ev gas height floor M Fr Ev H G Gas Floor At eq_refl(conj eq_refl eq_refl)dst src n Args). }
change scratchStart with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QbDd.
Module QbDe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL Qq1 QrD Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbAr QwC QaS.
Theorem YfPh {F}(en caller z:state 64 F)q args body ls rt r nt floor:code en=Yi ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaK floor(globals en) ->lreach(Yh guestFn_op_log)en q caller ->YN q(strlit "u256_to_be32")args ->entry_call caller(strlit "u256_to_be32")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return r),z) ->globals z=globals caller/\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory caller a.
Proof.
intros C Ln Nt Floor R Here En Run.
assert(HA:forall y sh args tl(s:state 64 F),lreach(Yh guestFn_op_log)en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart).
{ intros y sh es tl s At;exact(YfA3 en s floor _ C Floor(Yaa _ _ _ _ At)eq_refl). }
assert(Cu:code caller=Yi)by exact(Ydb _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YdNv en caller q args nt floor C Ln Nt HA R Here v1 o Av)as Bo.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord o]))(dec_clock caller))=Yi)by exact Cu.
change scratchStart with 2952790016 in Bo.
destruct(YdNg _ z o r Ce ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(G&W).
split;[exact G|intros a Side;apply W;change scratchStart with 2952790016 in Side;lia].
Qed.
End QbDe.
Module QbDf.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QaS QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import QbDW QbAr.
Import QbDX QbDd QbDe Qbn Qi7 QaA Qq0 QajX QbA Qut Qec QU QQ Qao QaG QZ Qak.
Import Parameters.
Definition YfPi f:=List.In f[strlit "memcpy";strlit "u256_to_be32";strlit "log_append"].
Lemma YfPj {F}(x z:state 64 F)f args r:code x=Yi ->YfPi f ->evaluate(panLang.Call(Some(None,None))f args,x)=(r,z) ->YaZ r ->exists body ls rt v y,QJ.entry_call x f args body ls rt/\evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) /\z=set_locals(locals x)y.
Proof.
intros C Names Run Flow.
assert(Safe:primitive_evm_safe_callee 6 f=true).
{ destruct Names as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yk6 _(YkF 6) (panLang.Call(Some(None,None))f args)Safe x z ex C Run). }
destruct(YbM _ _ _ _ _ Run Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
exact(call_none _ _ _ _ Run).
Qed.
Theorem YfPk {F}(en x z:state 64 F)args ev gas height floor r:mapped en ->YH ev ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 ->YaK floor(globals en) ->lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")args)x ->evaluate(panLang.Call(Some(None,None))(strlit "memcpy")args,x)=(r,z) ->YaZ r ->globals z=globals x/\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M Fr Ev H G Gas Floor At Run Flow;pose proof(Ydb _ _ _ _(proj1 M)At)as C.
destruct(YfPj x z _ _ r C(or_introl eq_refl)Run Flow)as(body&ls&rt&v&y&En&Copy& ->).
pose proof En as(vs&Args&Found&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YdMq Found)as ->.
split;[exact(YOF(set_locals ls(dec_clock x))y _ C Copy)|intros a Side].
pose proof(YfPg en x args ev gas height floor a M Fr Ev H G Gas Floor At Side)as Avoid.
exact(QbA.YhE _(set_locals ls(dec_clock x))a C(YdMs x args _ ls rt a C En Avoid) (_,set_locals ls(dec_clock x))(reached_root _ _)(QbA.checked_callee _ _ _ _ _ _ C En)_ y Copy).
Qed.
Theorem YfPl {F}(en x z:state 64 F)args nt floor r:code en=Yi ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaK floor(globals en) ->lreach log_body en(panLang.Call(Some(None,None))(strlit "u256_to_be32")args)x ->evaluate(panLang.Call(Some(None,None))(strlit "u256_to_be32")args,x)=(r,z) ->YaZ r ->globals z=globals x/\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros C Nt Bound Floor At Run Flow.
destruct(YfPj x z _ _ r(Ydb _ _ _ _ C At) (or_intror(or_introl eq_refl))Run Flow)as(body&ls&rt&v&y&En&Write& ->).
exact(YfPh en x y _ args body ls rt v nt floor C Nt Bound Floor At(conj eq_refl eq_refl)En Write).
Qed.
End QbDf.
Module QbDg.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import QbDW QbAr.
Import QbDX QbDf Qao.
Import panProps.
Import Parameters.
Lemma YfPm target f args:YfPF(panLang.Call target f args)=true ->target=Some(None,None) /\ YfPi f.
Proof.
destruct target as[[dest hand]|];try discriminate;destruct dest;try discriminate;destruct hand;try discriminate.
intro Hit;split;[reflexivity|];unfold YfPF in Hit;cbn[YfA5]in Hit;rewrite Bool.orb_false_l in Hit.
unfold YfPi;cbn[List.In].
repeat match type of Hit with context[match ?v with _=>_ end]=>destruct v;try discriminate Hit end;repeat rewrite andb_true_iff in Hit;repeat rewrite bool_decide_spec in Hit;intuition congruence.
Qed.
End QbDg.
Module QbDh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qax QdL QZ.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qae Qad Qbb QU QaA Qao QZ Qa6 QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QQ Qab Q2f QaS Qac QPr.
Import SourceAllocation.
Import QD7 QfC Qsf Qbz Qa3.
Import QT QN QU Qb9 Qa2 QaP Qao QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ QbD Qaq Qac Qbn QDC Qa3 Qub Qwi QLm QsB Qds Qmr QeU Qar Qaj QfC Qsf Qbz QaS Qae Qad Qa2 QaG Qgz QAt Qkj.
Open Scope N_scope.
Import QfC QaQ.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
Import QU2 QLm Qkj QAt QdU QbD Qsf QAe.
Local Opaque Yi guestAst evaluate.
Import QbDU ProtectedGlobal QbDV QAe.
Import Qhz QdS Qar QbE QdU QAt Qsf QfC QbDg QbDX.
Local Opaque Yi guestAst evaluate.
  Definition YfPn {F}(en:state 64 F)hp0 bs tx msg owns ev rec tail l(x:state 64 F):=xinv ev rec tail l x/\Yae x ev/\YZ x/\YfOu en x hp0 bs tx msg owns((ev,rec)::tail) /\ FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ memaddrs x=memaddrs en/\be x=be en/\exists h,Yn x h/\aligned 3 h/\w2n hp0<=w2n h<=w2n Yy.
Lemma YfPo {F}(en x y:state 64 F)root stack hp0 bs tx msg owns ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YfPn en hp0 bs tx msg owns ev rec tail l x ->YfPn en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Eq D B(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh).
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as G.
split;[exact(Ygk x y root stack ev rec tail l N Eq D Lx)|].
split;[exact(Yee x y ev Eq Bf)|].
split;[unfold YZ,YaI in*;rewrite G;exact Ba|].
split;[exact(YfOw en x y hp0 bs tx msg owns _ Mem Fz)|].
rewrite G,D,B;unfold Yn;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.
  Lemma YfPp {F}(en x y:state 64 F)root stack hp0 bs tx msg fence first owns ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->Yu2 en ev rec tail ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->YfPn en hp0 bs tx msg owns ev rec tail l x ->YfPn en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Ren H0 Pen G D B Keep(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Fr:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\YcF en p r).
{ pose proof Pen as(ActE&TlE&_).
intros p r[E|I];[injection E as<- <-;exact(conj Fe ActE)|split;[exact(proj2(Ymd _ _ _ _ _ N p r I))|exact(TlE p r I)]]. }
split;[exact(YfOy en x y root stack ev rec tail l hp0 N H0 Pen(proj2 Fz)G D Keep Lx)|].
split;[|split;[|split;[exact(frozen_frame en x y hp0 bs tx msg fence first owns _ Ren H0 Fr Keep Fz)|]]].
- exact(proj1(YfOz x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- exact(proj2(YfOz x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- rewrite G,D,B;unfold Yn;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.
Import Qa2 Qb9 QLm QCS Qq0 Qad Qbw Qax QlD QeL QbD QQ.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
Definition YfPq:=map strlit["heap_ptr";"bs";"ts"].
Lemma YfPr {F}(x t:state 64 F)f args p ls rt r: (forall key,List.In key YfPq ->preserves_key key 8 f=true) ->panSem.code x=Yi ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->forall key,List.In key YfPq ->FLOOKUP(globals t)key=FLOOKUP(globals x)key.
Proof.
intros K C(vs&_&L&_)E key In;rewrite C in L.
exact(YbK key 8 f(K key In)vs p ls rt L(set_locals ls(dec_clock x))t r C E).
Qed.
  Lemma YfPs {F} root(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg owns:mapped start ->nested_frames rootf stack((ev,rec)::tail) ->forall site args,YN site(strlit "alloc")args ->YcR root start(YfPn en hp0 bs tx msg owns ev rec tail l)site(strlit "alloc")args.
Proof.
intros M N site args Here x p ls rt r t At(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YfOs root start ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft&Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOX _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(bytes& -> &Arg& ->).
destruct(YdX(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&Orig&Room&Limit&_&Mem&G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord h1))in Orig.
unfold Yn in Hh;rewrite Hh in Orig;injection Orig as<-.
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction Nk;exact(eq_sym E)|reflexivity]. }
assert(Gq:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yab h bytes))).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
pose proof(Room(proj2 Sh))as Up.
assert(Grow:forall low,YaK low(globals x) ->YaK low(globals t)).
{ intros low(h2&H2&L2&U2);rewrite Hh in H2;injection H2 as<-;exists(Yab h bytes);split;[exact Gq|lia]. }
split;[exact(YfOo x t rootf stack ev rec tail l N Mem Dom Gk Grow Lx)|].
split;[exact Bft|split;[exact Bat|split;[exact(YfOw en x t hp0 bs tx msg owns _ Mem Fz)|]]].
rewrite !Gk by(intro E;discriminate E).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists(Yab h bytes);split;[exact Gq|split;[exact(Ymf h bytes)|lia]].
Qed.
  Lemma log_calls {F}(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg fence first owns:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->nested_frames rootf stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->forall site f args,YfPG f=true ->YN site f args ->YcR(Yh guestFn_op_log)en(YfPn en hp0 bs tx msg owns ev rec tail l)site f args.
Proof.
intros Cs Root M N Ren H0 site f args B Here.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
apply Ym0 in B;cbn in B.
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->YcR(Yh guestFn_op_log)en(YfPn en hp0 bs tx msg owns ev rec tail l)site f args).
{ intros Name x p ls rt r t At(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh)Enter Body Fl.
assert(Se:YcP f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct(YfOv _ en en rootf stack ev rec tail l hp0 bs tx msg fence first owns M N Ren H0 site f args Se Here x p ls rt r t At(conj Lx Fz)Enter Body Fl)as(Lt&Fzt).
destruct(Ywr _ en ev rec M Fe site f args Name Here x p ls rt r t At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bft&Bat).
destruct(YEI _ en x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1(proj1 Lx))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&_).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YSw)by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[YSw Yd8t Yjb YmU];cbn;auto 12).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(Kin _(or_intror(or_introl eq_refl)))),(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl))))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold Yn in*;rewrite(Keys _(Kin _(or_introl eq_refl)));exact Hh|exact(conj Ah Sh)]. }
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YfPn en hp0 bs tx msg owns ev rec tail l x ->YfPn en hp0 bs tx msg owns ev rec tail l y)by(intros x y E D Be;exact(YfPo en x y rootf stack hp0 bs tx msg owns ev rec tail l N E D Be)).
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- exact(Stack(or_introl eq_refl)).
- exact(reader_invocation _ en _ _ YfOp Same M site args Here).
- exact(Stack(or_intror(or_introl eq_refl))).
- exact(YfPs _ en en rootf stack ev rec tail l hp0 bs tx msg owns M N site args Here).
- intros x p ls rt r t At(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh)Enter Body Fl.
destruct(YfOx start en en _ rootf stack ev rec tail l hp0 bs tx msg fence first owns Cs Root M N Ren H0 site args Here x p ls rt r t At(conj(conj Lx Fz)(conj Bf Ba))Enter Body Fl)as((Lt&Fzt) &Bft&Bat).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(KK:forall key,List.In key YfPq ->preserves_key key 8(strlit "extend_memory")=true)by(intros key I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity).
pose proof(YfPr x t _ args p ls rt r KK(proj1 Mx)Enter Body)as Keys.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(or_intror(or_introl eq_refl))),(Keys _(or_intror(or_intror(or_introl eq_refl)))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold Yn in*;rewrite(Keys _(or_introl eq_refl));exact Hh|exact(conj Ah Sh)].
- exact(reader_invocation _ en _ _ YfOq Same M site args Here).
- exact(Stack(or_intror(or_intror eq_refl))).
Qed.
Import QbDf QbAr QaA Qi7 QqD SiteTracker Qbn Qaj.
Local Opaque Yi guestAst evaluate.
Lemma YfPt target args:YfPF(panLang.Call target(strlit "log_append")args)=true ->args=[Var Global(strlit "ev");Var Local(strlit "log")].
Proof.
destruct target as[[dest hand]|];try discriminate;destruct dest;try discriminate;destruct hand;try discriminate.
intro Hit;unfold YfPF in Hit;cbn[YfA5]in Hit;rewrite Bool.orb_false_l in Hit.
repeat match type of Hit with context[match ?v with _=>_ end]=>destruct v;try discriminate Hit end;repeat rewrite andb_true_iff in Hit;repeat rewrite bool_decide_spec in Hit;intuition congruence.
Qed.
  Theorem YfPu {F}(en:state 64 F)nt floor ev gas height(P:state 64 F->Prop):mapped en ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaK floor(globals en) ->YH ev ->YF en ev ->Yl en ev 16=Word height ->Yl en ev 64=Word gas ->w2n gas<=200000000 -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) -> (forall site f args,YfPG f=true ->YN site f args ->YcR(Yh guestFn_op_log)en P site f args) -> (forall x r y,lreach(Yh guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->P x ->evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->YaZ r ->P y) ->Yej(Yh guestFn_op_log)en P(Yh guestFn_op_log).
Proof.
intros M Nt Bound Alloc Fr Ev H G Gas Same Frame Calls Append.
refine(YfPH en nt floor P M Nt Alloc Same Frame Calls _).
intros target f args x r y Mark At Px Run Flow;destruct(YfPm _ _ _ Mark)as(-> &Names).
destruct Names as[<-|[<-|[<-|[]]]].
- destruct(YfPk en x y args ev gas height floor r M Fr Ev H G Gas Alloc At Run Flow)as(Keys&Words).
exact(Frame x y Keys(proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words Px).
- destruct(YfPl en x y args nt floor r(proj1 M)Nt Bound Alloc At Run Flow)as(Keys&Words).
exact(Frame x y Keys(proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words Px).
- pose proof(YfPt _ _ Mark)as ->.
exact(Append x r y At Px Run Flow).
Qed.
Lemma YfPv:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
  Lemma YfPw {F}(en x y:state 64 F)root stack ev rec tail l hp0 bs tx msg fence first owns r:mapped en ->nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->Yu2 en ev rec tail ->lreach(Yh guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->YfPn en hp0 bs tx msg owns ev rec tail l x ->YfP4 en x ev hp0 bs tx msg owns tail ->evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->YaZ r ->YfPn en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros M N Ren H0 Pen R Lx Ap E Fl.
pose proof Lx as(Xx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh).
assert(Cx:panSem.code x=Yi)by exact(Ydb _ _ _ _(proj1 M)R).
assert(Mx:mapped x)by(split;[exact Cx|rewrite Dx;exact(proj2 M)]).
destruct r as[rr|].
- exfalso.
assert(Normal:normal_or_return(Some rr)).
{ destruct rr as[| | | |rv|tag ex|evt];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 6)(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])ltac:(vm_compute;reflexivity)x y _ Cx E). }
destruct(YbM _ _ _ _ _ E Normal)as(_&_&_&_&_&_&_&_&_&Er&_);discriminate Er.
- destruct(call_none _ _ x y E)as(b&ls&rt&v&z&Enter&Body& ->).
destruct(Ydv x(strlit "log_append")_ b ls rt _ _ _ 0%nat(strlit "e")(Var Global(strlit "ev"))Cx Enter YfPv eq_refl eq_refl)as(w& -> &Ew&He).
destruct(Ydv x(strlit "log_append")_ _ ls rt _ _ _ 1%nat(strlit "log")(Var Local(strlit "log"))Cx Enter YfPv eq_refl eq_refl)as(lg&_&_&Hl).
pose proof Xx as(((Ev&_) &_) &_).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Ew;unfold YF in Ev;rewrite Ev in Ew;injection Ew as<-.
destruct(YfP8 en(set_locals ls(dec_clock x))z root stack ev rec tail l hp0 bs tx msg fence first owns lg h v N Ren H0 Pen Mx He Hl Hh(proj1 Sh)(proj2 Sh)Ah Xx Bf Ba Fz Ap Body)as(_&Xz&Bfz&Baz&Fzz&Kz&Dz&Bez&stop&Hst&Ast&Sst).
assert(Lz:YfPn en hp0 bs tx msg owns ev rec tail l z).
{ split;[exact Xz|split;[exact Bfz|split;[exact Baz|split;[exact Fzz|]]]].
rewrite(Kz(strlit "bs")ltac:(cbn;tauto)),(Kz(strlit "ts")ltac:(cbn;tauto)).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs z=memaddrs en);rewrite Dz;exact Dx|split;[change(be z=be en);rewrite Bez;exact Bx|]]]].
exists stop;split;[exact Hst|split;[exact Ast|lia]]. }
exact(YfPo en z _ root stack hp0 bs tx msg owns ev rec tail l N eq_refl eq_refl eq_refl Lz).
Qed.
  Lemma YfPx {F}(en:state 64 F)hp0 bs tx msg fence first owns ev rec tail l:xinv ev rec tail l en ->Yae en ev ->YZ en ->Y7 en bs tx msg fence first owns ->Yn en hp0 ->YfPn en hp0 bs tx msg owns ev rec tail l en.
Proof.
intros Lx Bf Ba Ren H0.
pose proof Ren as(h&_&_&_&H&Ah&Hi&_).
unfold Yn in H0,H;rewrite H0 in H;injection H as<-.
split;[exact Lx|split;[exact Bf|split;[exact Ba|split;[split;[intros;reflexivity|intros p r I tab T;split;[reflexivity|intros;reflexivity]]|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exists hp0;split;[exact H0|split;[exact Ah|lia]]]]]].
Qed.
  End QbDh.
Module QbDi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab Qax QdL.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ.
Import alignment.
Import Qad Qbb Qao Qa6 Qaa QN QT QnJ QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q2f Qac QPr.
Import SourceAllocation.
Import QD7 Qbz Qa3 QbW.
Import QT QN Qb9 QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import Qak QbD Qaq Qac QDC Qa3 Qub Qwi Qar Qaa Qaj Qbz Qad QbW Qgz QAt Qkj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.
Import QU2 Qkj QAt QbD QAe.
Local Opaque Yi guestAst evaluate.
Import ProtectedGlobal QbDV QAe.
Import Qhz QdS Qar QAt.
Import QbDX Qb9 QCS Qq0 Qad Qbw Qax QlD QeL QbD QQ Qi7 SiteTracker Qaj QNz Qgz Qub Qe0 Qzn QhK Qo3.
Import QiH Qaa QbE Qac QY Ql8 Qwi QbW.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
    Lemma YfPy {F}(start en:state 64 F)rootf stack ev rec tail:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->nested_frames rootf stack((ev,rec)::tail) ->forall site f args,YfPG f=true ->YN site f args ->YcR(Yh guestFn_op_log)en(fun x=>YaC x ev rec/\Yae x ev/\YZ x/\Yei en x ev rec)site f args.
Proof.
intros Cs Root M N site f args B Here x p ls rt r t At(Sx&Bf&Ba&Ox)Enter Body Fl.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply Ym0 in B;cbn in B.
assert(ByMem:memory t=memory x ->globals t=globals x ->YaC t ev rec/\Yae t ev/\YZ t/\Yei en t ev rec).
{ intros Mt Gt;assert(D:Yx t=Yx x)by(unfold Yx;rewrite Mt,Gt;reflexivity).
split;[exact(YeB x t ev rec D Sx)|split;[exact(Yee x t ev D Bf)|split;[unfold YZ,YaI in*;rewrite Gt;exact Ba|]]].
intros a A;rewrite Mt;exact(Ox a A). }
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- destruct(Ywr _ en ev rec M Fe site _ args(or_introl eq_refl)Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St&Bft&Bat).
destruct(YkU _ en en ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_&Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(YAn x t _ args p ls rt r YfOp(proj1 Mx)Enter Body)as(Mt&Gt);exact(ByMem Mt Gt).
- destruct(Ywr _ en ev rec M Fe site _ args(or_intror(or_introl eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St&Bft&Bat).
destruct(YkU _ en en ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_&Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(YfOs _ en ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft&Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfOX _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Look)as(bytes& -> &Arg& ->).
destruct(YdX(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&_&_&_&_&Mem&G).
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
split;[|split;[exact Bft|split;[exact Bat|intros a A;rewrite Mem;exact(Ox a A)]]].
apply(YfP0 x t ev rec Fe Gap);[intros k I;apply Gk;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];intro Eq;discriminate Eq|intros i _;rewrite Mem;reflexivity|intros off _;rewrite Mem;reflexivity|exact Sx].
- set(u:=set_locals ls(dec_clock x))in*.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkF 4)Ydc ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
split;[exact Sz|split;[exact Bz|split;[exact Az|]]].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcS x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YAn x t _ args p ls rt r YfOq(proj1 Mx)Enter Body)as(Mt&Gt);exact(ByMem Mt Gt).
- destruct(Ywr _ en ev rec M Fe site _ args(or_intror(or_intror eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St&Bft&Bat).
destruct(YkU _ en en ev rec site(strlit "pc_add")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_&Ot).
exact(conj St(conj Bft(conj Bat Ot))).
Qed.
  End QbDi.
Module QbDj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN Qj4 QbL Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfPz:prog 64:=Seq(Call(Some(None,None)) (strlit "op_log") [Op Sub[Var Local(strlit "op");Const(n2w 160)]]) (panLang.Return(Const(n2w 0))).
Lemma YfQ0(op:N) :160<=op<=164 ->exists n,Yge(n2w op)dispatcher=Some(n,Some YfPz).
Proof.
intros Range;assert(op=160 \/op=161 \/op=162 \/op=163 \/op=164)by lia.
destruct H as[->|[->|[->|[->| ->]]]];eexists;vm_compute;reflexivity.
Qed.
End QbDj.
Module QbDk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbDj QC7 QJ.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Theorem YfQ1 {F}(s t:state 64 F) (op:N)r(P:state 64 F->Prop): (forall x y,Yj y=Yj x ->P x ->P y) ->160<=op<=164 ->Ya s(strlit "op")(n2w op) ->mapped s -> (forall en z out,reached dispatcher s log_body en ->Yj en=Yj s ->Ya en(strlit "ntopics")(n2w(op-160)) ->evaluate(log_body,en)=(out,z) ->Yah out ->P z) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Frame Range Op M Body Run Flow;destruct(YfQ0 op Range)as(cost&Route).
pose proof(YGZ _ _ _ _ _ _ _ Route Op(reached_root dispatcher s))as Leaf.
destruct(YlE _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
set(args:=([panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w op-n2w 160:word 64)%w).
assert(Tval:w2n topics=op-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w op:word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(ls:=(FEMPTY|+ (strlit "ntopics",ValWord topics)) :fmap mlstring(panSem.v 64)).
assert(Look:lookup_code Yi(strlit "op_log")[ValWord topics]=Some(log_body,(ls,One))).
{ assert(Fn:FLOOKUP Yi(strlit "op_log")=Some([(strlit "ntopics",One)],(log_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide(list.LIST_REL(fun vs:mlstring*shape=>eq(snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true)by(apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(evaluate(Seq(panLang.Call(Some(None,None))(strlit "op_log")args)(panLang.Return(panLang.Const(n2w 0))),s)=(r,t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
rewrite A,(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals ls(dec_clock s))in*.
assert(Inside:reached dispatcher s log_body en).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|eapply called_run;exists[ValWord topics];split;[exact A|split;[rewrite(proj1 M);exact Look|exact Tick]]]. }
assert(Nt:Ya en(strlit "ntopics")(n2w(op-160)))by(rewrite<-Tval,n2w_w2n;reflexivity).
destruct(evaluate(log_body,en))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Logic.I)].
- injection Run as<- <-;eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Flow)].
Qed.
End QbDk.
Module QbDl.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ.
Open Scope N_scope.
Import QJ.
Open Scope N_scope.
Import Qr0.
Open Scope N_scope.
  Import QfP.
  Fixpoint evm_caught(allow:funname->bool)(p:prog 64):bool:=match p with|Raise e _=>negb(bool_decide(e=evm_tag)) |Dec _ _ _ b|While _ b=>evm_caught allow b|DecCall _ _ f _ b=>allow f&&evm_caught allow b|Seq a b|If _ a b=>evm_caught allow a&&evm_caught allow b|Call c f _=>match c with Some(_,Some(label,(_,b)))=>(allow f||bool_decide(label=evm_tag)) &&evm_caught allow b|_=>allow f end|_=>true end.
End QbDl.
Module Q82.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QRU Q2I QQ2 QN QT QJ ProtectedGlobal QcF Qas Qab Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QbDl QfP Qd2 Qcf QcF Q2I QJ.
  Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u -> (q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|exact(reached_child _ _ _ _ _ _ R1 Step)].
Qed.
Fixpoint exc_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else match p with|Dec _ _ _ b=>exc_target mark b|Seq a b=>if evm_caught YeZ a then exc_target mark b else None|_=>None end.
Definition YfQ2(p:prog 64):bool:=match p with Seq(Assign Global k _)_=>bool_decide(k=strlit "ev")|_=>false end.
Definition YfQ3:=match exc_target YfQ2(Yh guestFn_finish_child)with Some(Seq _(Seq _ t))=>t|_=>panLang.Skip end.
Definition parent_load:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 8)]).
Definition YfQ4:=Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))(Seq(Assign Global(strlit "cur_cont")parent_load)YfQ3).
Definition tail_names:=Eval vm_compute in call_closure 5000[] (Qcf.callees YfQ3).
Definition tail_allow f:=existsb(fun g=>bool_decide(g=f))tail_names.
Local Opaque evaluate Yi guestAst.
End Q82.
Module Q6i.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QdL.
Open Scope N_scope.
Import QaO.
  Definition dst_ok key(d:option(varkind*varname)):bool:=match d with Some(Local,name)=>negb(bool_decide(key=name))|_=>true end.
Fixpoint framed_h key(p:prog 64):bool:=match p with|Assign Local name _=>negb(bool_decide(key=name)) |Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>framed_h key b|Seq a b|If _ a b=>framed_h key a&&framed_h key b|Call(Some(d,None))_ _=>dst_ok key d|Call(Some(d,Some(_,(var,h))))_ _=>dst_ok key d&&negb(bool_decide(key=var)) &&framed_h key h|panLang.Return _|Raise _ _|panLang.Skip|Store _ _|Assign Global _ _=>true|_=>false end.
Lemma YfQ5 {F} key d(s t:state 64 F)rv:dst_ok key d=true ->FLOOKUP(locals(match d with Some(rk,rt)=>set_kvar rk rt rv(set_locals(locals s)t)|None=>set_locals(locals s)t end))key=FLOOKUP(locals s)key.
Proof.
intros D;destruct d as[[[]name]|];cbn[dst_ok]in D;cbn[set_kvar set_var set_locals set_global locals];try reflexivity.
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in D;discriminate D|reflexivity].
Qed.
Lemma YfQ6 {F} key:forall p,framed_h key p=true ->@Ya7S F key p.
Proof.
fix IH 1;intros p C.
destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[framed_h]in C;try discriminate C;try solve[apply Ya7T;exact(IH p C)].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(Ya7U key x st u);[exact(IH p C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct vk;[|reflexivity];cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[rewrite(proj2(bool_decide_spec _)eq_refl)in C;discriminate C|reflexivity].
- destruct(eval st ea)as[[[w]|xs|nm xs]|],(eval st eb);try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IH p1 A _ _ _ U ok).
+rewrite(IH p2 B _ _ _ E ok);exact(IH p1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IH p1 A _ _ _ E ok)|exact(IH p2 B _ _ _ E ok)].
- destruct o as[[d h]|];[|discriminate C].
destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
assert(Dk:dst_ok key d=true)by(destruct h as[[eid'[evar hp]]|];[apply Bool.andb_true_iff in C as[C _];apply Bool.andb_true_iff in C as[C _];exact C|exact C]).
destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as<- <-;contradiction].
+destruct(negb _);[injection E as<- <-;contradiction|].
destruct d as[[rk rt]|].
*destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-.
exact(YfQ5 key(Some(rk,rt))st u v Dk).
*injection E as<- <-;exact(YfQ5 key None st u v Dk).
+destruct h as[[eid'[evar hp]]|];[|injection E as<- <-;contradiction].
apply Bool.andb_true_iff in C as[C Ch];apply Bool.andb_true_iff in C as[_ Cv].
destruct(bool_decide(m=eid'));[|injection E as<- <-;contradiction].
destruct(FLOOKUP(eshapes st)m);[|injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction].
rewrite(IH hp Ch _ _ _ E ok);cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Cv;discriminate Cv|reflexivity].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh0]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
eapply(Ya7U key x st u);[exact(IH p C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
End Q6i.
Module Q6Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QRU Q2I QQ2 Qzt QU QN QT QJ ProtectedGlobal QcF Qas Qab Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM QcF Q2I QJ.
  Import Q82 QsL QjD Q6i QCJ.
Import lemmas.
  Fixpoint decl_names(n:nat)(p:prog 64):list mlstring:=match n,p with S n',Dec k _ _ b=>k::decl_names n' b|_,_=>[]end.
Fixpoint unmarked_decls(mark:prog 64->bool)(n:nat)(p:prog 64):bool:=match n,p with|O,_=>true|S n',Dec _ _ _ b=>negb(mark p) &&unmarked_decls mark n' b|S _,_=>false end.
Lemma YWJ {F} mark target(w s:state 64 F)k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->exists v,eval s e=Some v/\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.
Lemma hw_same {F}(s:state 64 F)k r:Ya(set_var k(ValWord r)s)k r.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Lemma YfQ7 {F}(s:state 64 F)k k2 v:bool_decide(k2=k)=false ->FLOOKUP(locals(set_var k2 v s))k=FLOOKUP(locals s)k.
Proof.
intros N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Definition YfQ8:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 0)]).
Definition YfQ9:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 16)]).
Example body_head:Yh guestFn_finish_child=Dec(strlit "rec")One(Var Global(strlit "cur_cont"))(Dec(strlit "child")One(Var Global(strlit "ev")) (Dec(strlit "parent")One YfQ8(Dec(strlit "kind")One YfQ9(QsL.drop_declarations 4(Yh guestFn_finish_child))))).
Proof. vm_compute;reflexivity. Qed.
Example body_rest:QsL.drop_declarations 7(QsL.drop_declarations 4(Yh guestFn_finish_child))=Seq YcE YfQ4/\ unmarked_decls YfQ2 7(QsL.drop_declarations 4(Yh guestFn_finish_child))=true/\ existsb(fun x=>bool_decide(x=strlit "parent"))(decl_names 7(QsL.drop_declarations 4(Yh guestFn_finish_child)))=false/\ existsb(fun x=>bool_decide(x=strlit "rec"))(decl_names 7(QsL.drop_declarations 4(Yh guestFn_finish_child)))=false/\ YfQ2(Seq YcE YfQ4)=false/\YfQ2 YfQ4=true/\ framed_h(strlit "parent")YcE=true/\framed_h(strlit "rec")YcE=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
  Lemma YfQA {F} mark target(w s:state 64 F)k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.
Lemma YfQB {F}(s:state 64 F)k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Definition create_branch:=match YcE with If _ a _=>a|q=>q end.
Example creation_shape:YcE=If(Cmp asm.Equal(Var Local(strlit "kind"))(Const(n2w 2)))create_branch panLang.Skip/\ existsb(fun x=>bool_decide(x=strlit "kind"))(decl_names 7(QsL.drop_declarations 4(Yh guestFn_finish_child)))=false/\ existsb(fun x=>bool_decide(x=strlit "child"))(decl_names 7(QsL.drop_declarations 4(Yh guestFn_finish_child)))=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfQC {F}(s mid:state 64 F)v:FLOOKUP(locals s)(strlit "kind")=Some v ->v<>ValWord(n2w 2) ->evaluate(YcE,s)=(None,mid) ->mid=s.
Proof.
intros Lk Ne E;destruct creation_shape as(Sh&_&_);rewrite Sh in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Lk in E.
destruct v as[[w]|xs|nm xs];cbn in E;try discriminate E.
destruct(bool_decide(w=n2w 2))eqn:Cw.
- exfalso;apply Ne;apply bool_decide_spec in Cw;now subst.
- assert(Z:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
rewrite Z in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;now injection E as<-.
Qed.
End Q6Y.
Module QzL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QRU Q2I QQ2 QaG QU QN QT QJ Qag ProtectedGlobal QcF Qas Qab Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5d Q9P QaP Q9F Qb5e Qb5f QaM Qag Qd2 Qcf QcF Q2I QJ.
  Import SiteTracker Q6Y Q82 QsL QjD Q6i QCJ.
Import lemmas.
    Lemma YfQD {F} root(start:state 64 F)q u:lreach root start q u -> (q=root/\u=start) \/exists p1 s1,lchild root start p1 s1/\lreach p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply lr0].
- exists p1,s1;split;[exact S1|exact(lrs _ _ _ _ _ _ R1 Step)].
Qed.
Lemma YfQE {F} k sh e b(s u:state 64 F)q:lreach(Dec k sh e b)s q u ->u=s \/exists v,eval s e=Some v/\lreach b(set_var k v s)q u.
Proof.
intros R;destruct(YfQD _ _ _ _ R)as[[_ ->]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;eauto.
Qed.
Lemma YfQF {F} a b(s u:state 64 F)q:lreach(Seq a b)s q u ->u=s \/lreach a s q u \/exists m,evaluate(a,s)=(None,m) /\lreach b m q u.
Proof.
intros R;destruct(YfQD _ _ _ _ R)as[[_ ->]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;[left;exact R1|right;eauto].
Qed.
Lemma YfQG {F} vk k e(s u:state 64 F)q:lreach(Assign vk k e)s q u ->u=s.
Proof. intros R;destruct(YfQD _ _ _ _ R)as[[_ ->]|(p1&s1&S1&R1)];[reflexivity|inversion S1]. Qed.
Section KeepsLexical.
Variable key:mlstring.
Variable allow:funname->bool.
Hypothesis closed:forallb(entry_ok key allow)(functions guestAst)=true.
Lemma YpE {F} p(s u:state 64 F)q:code s=Yi ->keeps_key key allow p=true ->lreach p s q u ->keeps_key key allow q=true/\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C K R;induction R as[|p' s' q u R IH L];[split;[exact K|reflexivity]|].
destruct IH as(Kp&Gs).
assert(Cs:code s'=Yi)by exact(Ydb _ _ _ _ C R).
destruct L;cbn[keeps_key]in Kp.
- split;[exact Kp|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka _];split;[exact Ka|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[exact Kb|].
match goal with E:evaluate(?a,?st)=(None,_) |- _=>rewrite(Yap key allow closed(a,st)Cs Ka _ _ E)end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[destruct(negb _);assumption|exact Gs].
- split;[exact Kp|exact Gs].
- split;[exact Kp|].
match goal with E:evaluate(?a,dec_clock ?st)=_|- _=>rewrite(Yap key allow closed(a,dec_clock st)Cs Kp _ _ E)end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Kf Kd];apply Bool.andb_true_iff in Kd as[_ Kh].
split;[exact Kh|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_|- _=>pose proof(YBv key allow closed st _ _ bd l r Cs En Kf)as Kb;rewrite<-Gs;exact(Yap key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E)end.
- apply Bool.andb_true_iff in Kp as[Kf Kq];split;[exact Kq|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_|- _=>pose proof(YBv key allow closed st _ _ bd l r Cs En Kf)as Kb;rewrite<-Gs;exact(Yap key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E)end.
Qed.
End KeepsLexical.
Lemma YfQH {F} n:forall p(s u:state 64 F)q,unmarked_decls(fun _=>false)n p=true ->lreach p s q u ->globals u=globals s \/exists sn,lreach(QsL.drop_declarations n p)sn q u/\Yj sn=Yj s/\ forall k,existsb(fun x=>bool_decide(x=k))(decl_names n p)=false ->FLOOKUP(locals sn)k=FLOOKUP(locals s)k.
Proof.
induction n as[|n IH];intros p s u q U R.
- right;exists s;split;[exact R|split;[reflexivity|reflexivity]].
- destruct p;cbn in U;try discriminate U.
destruct(YfQE _ _ _ _ _ _ _ R)as[->|(v&Ev&R1)];[now left|].
destruct(IH p(set_var m v s)u q U R1)as[G|(sn&Rn&Fn&Ln)];[now left|right].
exists sn;split;[exact Rn|split;[exact Fn|]].
intros k N;cbn[decl_names existsb]in N;apply Bool.orb_false_iff in N as[N1 N2].
rewrite(Ln k N2);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N1;discriminate N1.
Qed.
Definition YfQI:=Eval vm_compute in call_closure 5000[] (Qcf.callees(Yh guestFn_finish_child)).
Definition YfQJ f:=existsb(fun g=>bool_decide(g=f))YfQI.
Example finish_ev_checks:keeps_key(strlit "ev")YfQJ YcE=true/\keeps_key(strlit "ev")YfQJ YfQ3=true/\ forallb(entry_ok(strlit "ev")YfQJ)(functions guestAst)=true/\ unmarked_decls(fun _=>false)7(QsL.drop_declarations 4(Yh guestFn_finish_child))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfQK {F}(s:state 64 F)k k2 v:bool_decide(k2=k)=false ->FLOOKUP(globals(set_global k2 v s))k=FLOOKUP(globals s)k.
Proof.
intros N;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Lemma YfQL {F}(s:state 64 F)k v:FLOOKUP(globals(set_global k v s))k=Some v.
Proof. cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YfQM {F}(fin u:state 64 F)q child old parent:code fin=Yi ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->lreach(Yh guestFn_finish_child)fin q u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) \/FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent).
Proof.
intros Cf Ev Cur Par R.
destruct finish_ev_checks as(K1&KT&Cl&Un).
destruct body_rest as(Rest&_&Np&_&_&_&Fpar&_).
rewrite body_head in R.
destruct(YfQE _ _ _ _ _ _ _ R)as[->|(v1&E1&R1)];[now left|].
assert(V1:v1=ValWord old).
{ cbn[eval]in E1;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v1)in E1;rewrite Cur in E1;now injection E1. }
subst v1.
destruct(YfQE _ _ _ _ _ _ _ R1)as[->|(v2&E2&R2)];[now left|].
destruct(YfQE _ _ _ _ _ _ _ R2)as[->|(v3&E3&R3)];[now left|].
set(s1:=set_var(strlit "rec")(ValWord old)fin)in*.
set(s2:=set_var(strlit "child")v2 s1)in*.
assert(H2:Ya s2(strlit "rec")old).
{ unfold Ya,s2;rewrite YfQ7 by(vm_compute;reflexivity);exact(hw_same fin _ old). }
pose proof(YeTH s2 _ _ _ _ H2 E3)as V3.
rewrite(proj1 WORD_ADD_0(n2w 0)),(proj1 WORD_ADD_0 old)in V3.
change(v3=Val(memory fin old))in V3;rewrite Par in V3;subst v3.
destruct(YfQE _ _ _ _ _ _ _ R3)as[->|(v4&E4&R4)];[now left|].
set(s3:=set_var(strlit "parent")(ValWord parent)s2)in*.
set(s4:=set_var(strlit "kind")v4 s3)in*.
destruct(YfQH 7 _ s4 u q Un R4)as[G|(s11&R11&SF&L11)];[left;rewrite G;exact Ev|].
rewrite Rest in R11.
assert(Ev11:FLOOKUP(globals s11)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj s11))(strlit "ev")=Some(ValWord child));rewrite SF;exact Ev).
assert(C11:code s11=Yi)by(change(code(Yj s11)=Yi);rewrite SF;exact Cf).
assert(Lp11:FLOOKUP(locals s11)(strlit "parent")=Some(ValWord parent)).
{ rewrite(L11 _ Np);unfold s4;rewrite YfQ7 by(vm_compute;reflexivity);exact(hw_same s2 _ parent). }
destruct(YfQF _ _ _ _ _ R11)as[->|[Ri|(mid&Emid&Rm)]];[now left| |].
{ left;rewrite(proj2(YpE _ _ Cl _ _ _ _ C11 K1 Ri));exact Ev11. }
assert(EvM:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(rewrite(Yap _ _ Cl(YcE,s11)C11 K1 _ _ Emid);exact Ev11).
assert(CM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emid)C11).
assert(LpM:FLOOKUP(locals mid)(strlit "parent")=Some(ValWord parent))by(rewrite(YfQ6 _ _ Fpar s11 mid None Emid Logic.I);exact Lp11).
unfold YfQ4 in Rm.
destruct(YfQF _ _ _ _ _ Rm)as[->|[Ra|(w1&A1&Rw)]];[now left|left;rewrite(YfQG _ _ _ _ _ _ Ra);exact EvM|].
rewrite evaluate_eqn in A1;cbn[evaluate_body eval]in A1;rewrite LpM in A1.
destruct(is_valid_value _ _ _ _)in A1;[injection A1 as<-|discriminate A1].
set(w:=set_global(strlit "ev")(ValWord parent)mid)in*.
assert(EvW:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by exact(YfQL mid _ _).
destruct(YfQF _ _ _ _ _ Rw)as[->|[Rc|(w2&A2&Rt)]];[now right|right;rewrite(YfQG _ _ _ _ _ _ Rc);exact EvW|].
rewrite evaluate_eqn in A2;cbn[evaluate_body]in A2.
destruct(eval w parent_load)as[val|];[|discriminate A2].
destruct(is_valid_value _ _ _ _)in A2;[injection A2 as<-|discriminate A2].
assert(Ew2:FLOOKUP(globals(set_global(strlit "cur_cont")val w))(strlit "ev")=Some(ValWord parent))by(rewrite YfQK by(vm_compute;reflexivity);exact EvW).
right;rewrite(proj2(YpE _ _ Cl _(set_global(strlit "cur_cont")val w)_ _ CM KT Rt));exact Ew2.
Qed.
Corollary YfQN {F}(fin u:state 64 F)q child old parent:code fin=Yi ->YF fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->YH child ->YH parent ->lreach(Yh guestFn_finish_child)fin q u ->exists ev,YF u ev/\YH ev.
Proof.
intros Cf Ev Cur Par Fc Fp R.
destruct(YfQM fin u q child old parent Cf Ev Cur Par R)as[E|E];[exists child|exists parent];split;assumption.
Qed.
End QzL.
