From Candidate Require Import ProofBatch0044 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0017 ProofBatch0048 ProofBatch0041 ProofBatch0045 ProofBatch0021 ProofBatch0037 ProofBatch0042 ProofBatch0043 ProofBatch0047 ProofBatch0009 ProofBatch0011 ProofBatch0027 ProofBatch0033 ProofBatch0014 ProofBatch0038 ProofBatch0046 ProofBatch0018 ProofBatch0022 ProofBatch0008 ProofBatch0019 ProofBatch0020 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QaR8.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qlv QoR Qjb.
Import Parameters.
Import QoR QcT QaW QaI Qlv QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qlv QcT QaW QbX QoM Qa6Q Qns QaR3 QaR4 QaR2 QaR5 Qt7 QaLi QaR7.
Lemma Ycah {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yb29 s ->YLC s(strlit "level")=Some One.
Proof.
intros M B At;destruct insert_loop_sites as(_&_&Route).
destruct(YeX _ _ _ _ _ _ Route(proj1 M)At)as(entry&Site&p1&x& [= <-] &D1&p2&y& [= <-] &D2&p3&z& [= <-] &D3&_& <-).
destruct(YcaB start entry M B Site)as((key&len&floor&K&L&Lv&Slice&Cap) &ptr&size&P&V).
destruct(YcaG start entry M Site)as(node&Nd).
inversion D1;subst;inversion D2;subst;inversion D3;subst.
repeat match goal with H:eval _(panLang.Const _)=Some _|- _=>injection H as<- end.
unfold YLC;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lv;reflexivity.
Qed.
Theorem Ycai {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->YLC s(strlit "level")=Some One.
Proof.
intros M B Site;remember(clock start-clock s)as fuel eqn:Time;revert s Site Time.
induction fuel as[n IH]using(well_founded_induction N.lt_wf_0);intros s Site ->.
destruct insert_loop_sites as((D&P) &Sites&Route).
destruct(Ygm _ _ _ D P QG.entry_call start s(While Yd1 Ydi) (proj1 M)eq_refl eq_refl Site eq_refl)as(p&before&At&Edge& [Marked|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _(proj1 M)At Marked)as Member;rewrite Sites in Member.
destruct Member as[<-|[<-|[]]].
- assert(Same:s=before)by(inversion Edge;subst;reflexivity);subst s;exact(Ycah start before M B At).
- inversion Edge;subst.
assert(Run:evaluate(Ydi,dec_clock before)=(None,s)).
{ destruct H6 as[->| ->];[exact H4|exact(False_rect _(YD6 Ydi eq_refl _ _ H4))]. }
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock s<=clock before-1)in Drop.
pose proof(Yas _ _ _ _ At)as Clock.
rewrite(YbG1(strlit "level")Ydi eq_refl _ _ None Run I).
exact(IH(clock start-clock before)ltac:(lia)before At eq_refl).
Qed.
Theorem Ycaj {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "go")(n2w 1) ->YcK9 s.
Proof.
intros M B At Go;destruct(YcaI start s M B At)as[Off|(key&len&floor&ptr&size&Cur&K&Kl&P&V&Slice&Cap)].
- unfold inactive,Ya in Off,Go;rewrite Go in Off;discriminate.
- pose proof(Ycai start s M B At)as Shape;unfold YLC in Shape.
destruct(FLOOKUP(locals s)(strlit "level"))as[v|]eqn:L;[|discriminate];injection Shape as Sh.
destruct(YfI v Sh)as[level ->]. exists key,len,level,floor,ptr,size.
exact(conj K(conj L(conj Kl(conj P(conj V(conj Slice(Ycag start s level len M B At Go L Kl))))))).
Qed.
End QaR8.
Module QaR9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QAr Q8T QRE QgM QaMZ Qns QdH Qa6Q Qd0 Qa1 Qgh QcN.
Definition Ycak {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds node key len ptr size,reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "node")node ->Ya s(strlit "result")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YdA s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->YeC s h hp live kinds key len ->Yk0 s key len(n2w 0)ptr size ->YcO s hdr ->evaluate(While Yd1 Ydi,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\YcO t hdr.
Theorem Ycal {F}(start s t:state 64 F)h hp live kinds node key len ptr size ret hdr lower:Ycak start h hdr lower ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Ya s(strlit "node")node ->YdA s h hp live kinds ->live node ->node<>n2w 0 ->(kinds node=extension_block \/kinds node=branch_block) ->YeC s h hp live kinds key len ->Yk0 s key len(n2w 0)ptr size ->YcO s hdr ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists r,ret=ValWord r/\path_returned_root t h r/\YcO t hdr.
Proof.
intros Body At Nd Pool In Nz Kind Buf Keys Table Run Time;rewrite insertion_prologue_checked in Run,At;unfold Yb2B,Yb2A in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb29 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While Yd1 Ydi,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfU(While Yd1 Ydi)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nd).
assert(Args:Yk0 entry key len(n2w 0)ptr size)by(unfold entry,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(evaluate_clock _ _ _ _ Run)as Clock;cbn[YcX set_locals clock]in Time.
destruct(Body entry u hp live kinds node key len ptr size Site N eq_refl eq_refl eq_refl Pool In Nz Kind Buf Args Table Loop ltac:(lia))as(r&R&Ready&Tab).
destruct(YmR u _(Var Local(strlit "result"))r ret R Run)as(-> & ->);exists r;auto.
Qed.
End QaR9.
Module QaRA.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QaN QgM.
Import QaX QAT QbX QAr QRE QgV.
Import QaMR QaPm QaPn QaR0 Qa6F QaFj QaFl Qaj Qdb.
Theorem Ycam(track:bool) {F}(s t:state 64 F)h hp live kinds hdr slot r:code s=Yi ->YdA s h hp live kinds ->(YkA track)s hdr ->w2n hdr<=w2n h ->YZ8 live kinds slot ->YfX live r ->Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(YUl,s)=(None,t) ->YdA t h hp live kinds/\(YkA track)t hdr/\(forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ (forall root,Ya s(strlit "result")root ->Ya t(strlit "result")root) /\ memory t slot=panSem.Word r/\(forall a,a<>slot ->memory t a=memory s a) /\ forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C P T Low Slot V S R E;rewrite insertion_tail_shape in E;destruct(Ya5 _ _ _ _ E)as(u&Put&Rotate).
destruct((Yca6 track)s u h hp live kinds hdr slot r P T Low Slot V S R Put)as(Pu&Tu&Bu&Loc&_&Cell&Away).
pose proof(YgH no_reads(@Yh3 F)Y6w eq_refl u t None ltac:(rewrite(evaluate_code_invariant _ _ _ _ Put);exact C)Rotate)as Obs.
pose proof(f_equal fst Obs:memory t=memory u)as Mem;pose proof(f_equal snd Obs:globals t=globals u)as Gl.
pose proof(evaluate_invariants _ _ _ _ Rotate)as(D&_&BE&_);destruct(YSo u t h hp live kinds Mem Gl D BE)as(Pt&Bt).
split;[exact(Pt Pu)|split;[apply((Y84 track)u t hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[intros k l Buf;exact(Bt _ _(Bu _ _ Buf))|split]]].
- intros root Old;unfold Ya;rewrite(Ybg(strlit "result")Y6w eq_refl _ _ _ Rotate I),Loc;exact Old.
- rewrite Mem;split;[exact Cell|split;[exact Away|]];intros next child Ns Nc;apply(Ybuq u t next child);[unfold Ya;rewrite Loc;exact Ns|unfold Ya;rewrite Loc;exact Nc|exact Rotate].
Qed.
Definition Ycan {F} := @Ycam true F.
End QaRA.
Module QaRB.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QI2 QgM.
Import QaX QAT QbX QAr Q8T QRE QgM Qa6E QSg Quu QaP3 QaMZ QaQw QI2 QaR0 QaLj QaFn.
Lemma Ycao live kinds a:YZ8 live kinds a ->Y4A kinds live a.
Proof. intros(n&In& [(K& ->)|(K&i&Small& ->)]);exists n;split;[exact In|right;rewrite K;reflexivity|exact In|right;rewrite K;exists i;auto]. Qed.
Theorem Ycap(track:bool) {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->reached QG.entry_call start Yqt s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Yqt,s)=(None,t) ->Ya t(strlit "go")(n2w 1) ->forall a,YZ8 live kinds a ->memory t a=memory s a.
Proof.
intros M At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 3)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yqt in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ynk _ _ _ _ G)in E;destruct(YwI _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 3)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(YxK s node 0(n2w 3)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 3))by reflexivity.
destruct(YcHD en x(n2w 3)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya5 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y3Y;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof((YcX4 track)en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcLz en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 3))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 3)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 3)(n2w 2)Ku)as T2.
rewrite(Ynk _ _ _ _ T1),(Ynk _ _ _ _ T2)in Choice.
assert(Args:Yk0 u key len level ptr size)by(unfold Yk0,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
destruct((Yca1 track)u z h hp live kinds hdr node key len level ptr size Cu Post Tu Low In Kind(KeepBuf _ _ Buf)Nu Args Bound Off Choice)as(Pz&Tz&Bz&R&Arm).
intros On a Slot;destruct Arm as[(Done&_)|(i&Small&Active&NextS&NextN&Valid&Mem)].
- assert(ExitOff:Ya(YcX s z(strlit "k"))(strlit "go")(n2w 0))by(apply YcJ;[discriminate|exact Done]);unfold Ya in ExitOff,On;pose proof(eq_trans(eq_sym ExitOff)On)as Bad;discriminate Bad.
- change(memory z a=memory s a);rewrite Mem.
destruct(Ybiu en u node C Ne W)as(_&Away).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(YcKA(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(Ycao _ _ _ Slot))as Out.
apply Away;unfold Ybv1 in Out;tauto.
Qed.
End QaRB.
Module QaRC.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QaC QaN QgM.
Import QaX QAT QbX QgM Qa6E Qa6F Qns QdH QbC QaQx QaMZ QRE QAr QyY QaRA QaR0 QaRB.
Theorem Ycaq(track:bool) {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:mapped start ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live node ->kinds node=branch_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->YZ8 live kinds oldslot ->memory s oldslot=Word node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->(YkA track)s hdr ->evaluate(Ydi,s)=(None,t) ->YdA t h hp live kinds/\(YkA track)t hdr/\YeC t h hp live kinds key len/\Ya t(strlit "result")root/\ (Ya t(strlit "go")(n2w 0) \/exists i,i<16/\let slot:=slot_address node i in let child:=theWord(memory t slot)in Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")slot/\Ya t(strlit "node")child/\YfX live child).
Proof.
intros M At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
destruct((Yca2 track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as(Pz&Tz&Bz&R&Action).
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybg(strlit "slot")Yqt eq_refl _ _ _ Choice I)|rewrite(Ybg(strlit "result")Yqt eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct((Ycam track)z fin h hp live kinds hdr oldslot node C Pz Tz Low Parent(or_intror In)(proj1 Sz)R Tail)as(Pf&Tf&Bf&Result&Cell&Away&Select).
split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _(Bz _ _ Buf))|split;[repeat(apply YcJ;[discriminate|]);exact(Result _(proj2 Sz))|]]]].
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybg(strlit "go")YUl eq_refl _ _ _ Tail I);exact H).
destruct Action as[Done|(i&Small&On&S&Ch&Valid)].
- left;repeat(apply YcJ;[discriminate|]);exact(Go _ Done).
- assert(Before:memory z oldslot=Word node).
{ rewrite((Ycap track)start en z h hp live kinds node key len level ptr size hdr M Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice On oldslot Parent);exact Old. }
assert(Mem:forall a,memory fin a=memory z a)by(intros a;destruct(decide(a=oldslot))as[->|Other];[rewrite Cell,Before;reflexivity|exact(Away _ Other)]).
destruct(Select _ _ S Ch)as(Sf&Cf);right;exists i;split;[exact Small|];cbv zeta.
change(memory _)with(memory fin);rewrite Mem;split;[repeat(apply YcJ;[discriminate|]);exact(Go _ On)|split;[repeat(apply YcJ;[discriminate|]);exact Sf|split;[repeat(apply YcJ;[discriminate|]);exact Cf|exact Valid]]].
Qed.
Definition Ycar {F} := @Ycaq true F.
End QaRC.
Module QaRD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QaN QgM.
Import QaX QAT QbX QgM Qns QdH Qd0.
Import QaQz QaR0 QaMZ QRE QcN QaR8 QyY Q8T QAr.
Definition Ycas {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds root slot child key len level ptr size,reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "result")root ->Ya s(strlit "slot")slot ->Ya s(strlit "node")child ->memory s slot=Word child ->YdA s h hp live kinds ->YcO s hdr ->live root ->YfX live child ->YZ8 live kinds slot ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->evaluate(While Yd1 Ydi,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\YcO t hdr.
Theorem Ycat {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Ycas start h hdr lower ->reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "go")(n2w 1) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "node")node ->YdA s h hp live kinds ->YcO s hdr ->live node ->kinds node=branch_block ->node<>n2w 0 ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->evaluate(While Yd1 Ydi,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\YcO t hdr.
Proof.
intros M B Low Later At Go Slot N Pool Table In Kind Nz Buf Keys Bound E Time.
assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Yca5 start(dec_clock s)u h hp live kinds hdr node key len level ptr size M Site Pool In Kind Nz N Slot Buf Keys Bound Low Table Row)as(P&T&KeyB&Result&Act).
destruct Act as[Off|(i&Small&On&Sl&Nd&Ch)].
+assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists node;split;[exact Result|split;[apply Y3Y;exists hp,live,kinds;exact(conj P(or_intror In))|exact T]].
+assert(Next:reached QG.entry_call start(While Yd1 Ydi)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(Ycaj start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydi=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybg name Ydi Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
set(slot:=slot_address node i)in*;set(child:=theWord(memory u slot))in*.
apply(Later u t hp live kinds node slot child k l lev v n Next On Result Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact In|exact Ch|exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End QaRD.
Module QaRE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QR5 QgM.
Import asm.
Import QaM8 QAr QaPd QaPl QaMP QaMJ QRE QcN.
Theorem Ycau {F}(start s t:state 64 F)h hp live kinds hdr key len level dst:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKy)s ->YdA s h hp live kinds ->YeC s h hp live kinds key len ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "key")key ->Ya s(strlit "klen")len ->Ya s(strlit "level")level ->w2n level<=w2n len ->evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "node_new_leaf")YcKy,s)=(None,t) ->Ya t dst hp/\YIK s t h hp live kinds hp leaf_block/\YcO t hdr.
Proof.
intros M B Site Pool Buffer Low Table K L Lv Bound E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Leaf& ->).
assert(At:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Site|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
unfold YcKy in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite K,Lv,L in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[ptr|],(FLOOKUP(locals s)(strlit "vlen"))as[size|];try discriminate Args.
change(Some[ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ptr;size]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),D in Look.
destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Sh as[_ Types];apply bool_decide_spec in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
repeat match goal with S:One=shape_of ?val|- _=>let w:=fresh "word" in destruct(YfI val(eq_sym S))as(w& ->);clear S end.
lazymatch type of Leaf with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Sc:forall k,List.In k(List.map strlit["nib";"nlen";"vptr";"vlen"]) ->exists w,Ya entry k w).
{ intros k[<-|[<-|[<-|[<-|[]]]]];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;eexists;reflexivity. }
assert(Ni:Ya entry(strlit "nib")(key+level)%w/\Ya entry(strlit "nlen")(len-level)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Sc(strlit "vptr")ltac:(cbn;tauto))as(p&Pt);destruct(Sc(strlit "vlen")ltac:(cbn;tauto))as(l&Vl).
pose proof(YcLe s h hp live kinds key len level Buffer Bound)as Suffix.
destruct(YcY3 start entry z h hp live kinds hdr(key+level)%w(len-level)%w p l v M B At Pool Suffix Low Table(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(R&_&Tab&_).
destruct(YcLO start entry z h hp live kinds(key+level)%w(len-level)%w p l v M B At Pool Suffix(proj1 Ni)(proj2 Ni)Pt Vl Leaf)as(_&Pz&Bz).
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply YcYG;[exact Pool|exact Pz|exact Bz]|exact Tab]].
Qed.
End QaRE.
Module QaRF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QaN QgM.
Import QaX QAT QbX QgM Qa6F QgX Qns QdH QbC QaMZ QcN QRE QAr QaRA QaR0 QaRE QaM8 Q8T.
Lemma Ycav(live more:word 64->Prop)(kinds ks:word 64->trie_block_kind)slot: (forall n,live n ->more n/\ks n=kinds n) ->YZ8 live kinds slot ->YZ8 more ks slot.
Proof. intros Grow(n&In&Cases);destruct(Grow n In)as(M&K);exists n;rewrite K;auto. Qed.
Theorem Ycaw {F}(start s t:state 64 F)h hp live kinds hdr root slot key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live root ->Ya s(strlit "node")(n2w 0) ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YZ8 live kinds slot ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(Ydi,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\path_returned_root t h root/\YcO t hdr.
Proof.
intros M Base At Pool In Node Slot Root Parent Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")(n2w 0))by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(branch_guard en _(n2w 0)(n2w 0)Nd)as Test;rewrite(Yrw _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ en _ Test))as Leaf.
destruct Args as(K&Len&Lv&_).
destruct(Ycau start en z h hp live kinds hdr key len level(strlit "r")M Base Leaf Pool Buf Low Table K Len Lv Bound Choice)as(R& (nh&more&ks&Pz&Fresh&_&Grow&_) &Tz).
assert(Kept:forall k w,framed k(panLang.Call(Some(Some(Local,strlit "r"),None))(strlit "node_new_leaf")YcKy)=true ->Ya en k w ->Ya z k w).
{ intros k w Fr H;unfold Ya;rewrite(Ybg k _ Fr _ _ _ Choice I);exact H. }
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Kept;[reflexivity|]|split;apply Kept;[reflexivity| |reflexivity|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Leaf)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(Ycan z fin h nh more ks hdr slot hp C Pz Tz Low(Ycav _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybg(strlit "go")YUl eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply YcJ;[discriminate|]);exact Done|split;[repeat(apply YcJ;[discriminate|]);exact(Result _ Rs)|split;[apply Y3Y;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End QaRF.
Module QaRG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QaLb Qa7R Qgh QaQH QaPl.
Theorem Ycax {F}(start s t:state 64 F)h hp live kinds nib pl child ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y0h s ->YdA s h hp live kinds ->YeC s h hp live kinds nib pl ->live child ->Ya s(strlit "ek")nib ->Ya s(strlit "pl")pl ->Ya s(strlit "br")child ->evaluate(Y0h,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YIK s t h hp live kinds r k.
Proof.
intros M B At Pool Buf Valid X Y Z E.
let p:=eval hnf in Y0h in lazymatch p with Seq(If ?g ?c panLang.Skip)?k=>set(guard:=g);set(call:=c);set(last:=k)end.
change(evaluate(Seq(If guard call panLang.Skip)last,s)=(Some(panSem.Return ret),t))in E.
assert(Direct:evaluate(last,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YIK s t h hp live kinds r k).
{ intro R;destruct(YmR s t(Var Local(strlit "br"))child ret Z R)as(-> & ->);exists child,(kinds child);split;[reflexivity|exists hp,live,kinds;split;[exact Pool|split;[exact Valid|auto 6]]] . }
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choice;cbn[evaluate_body]in Choice.
destruct(eval s guard)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run(If guard call panLang.Skip)last s))as AtIf.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run guard call panLang.Skip s w G))as Side.
destruct(negb _)eqn:Sel in Choice,Side.
- destruct(Yb9O s t guard(strlit "node_new_ext")_ last ret E)as[Tail|R];[|now apply Direct].
destruct(YcZD start s t h hp live kinds _ _ _ nib pl child ret M B Side Pool Buf(or_intror Valid)X Y Z Tail)as(R&P);exists hp,extension_block;auto.
- rewrite(evaluate_eqn panLang.Skip)in Choice;exact(Direct Choice).
Qed.
End QaRG.
Module QaRH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QLW QaKa QaMN QaLc QaLb Qdd QaMP QaRG QaPl.
Theorem Ycay {F}(start s t:state 64 F)h hp live kinds ek el rk rl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcJz s ->YdA s h hp live kinds ->YeC s h hp live kinds ek el ->YeC s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<=w2n el ->w2n pl<=w2n rl ->evaluate(YcJz,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YIK s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl Pl V VL B1 B2 E.
let p:=eval hnf in YcJz in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_create_branch_from_two_leaves")es Y0h,s)=(Some(panSem.Return ret),t))in E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
let a:=eval hnf in es in lazymatch a with[?k;?l;?v;?vl;?k2;?l2;?v2;?vl2]=>change(extra.OPT_MMAP(eval s)[k;l;v;vl;k2;l2;v2;vl2]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s v)as[vp|]eqn:P;[|repeat destruct(eval s _)in Args;discriminate Args];destruct(eval s vl)as[vn|]eqn:Sz;[|repeat destruct(eval s _)in Args;discriminate Args]end.
destruct(YgT _ _ _ P)as(oldp& ->);destruct(YgT _ _ _ Sz)as(oldsz& ->).
cbn[eval extra.OPT_MMAP]in Args;rewrite Ek,El,Rk,Rl,Pl,V,VL in Args.
change(Some[ValWord(ek+(pl+n2w 0))%w;ValWord(el-pl)%w;ValWord oldp;ValWord oldsz;ValWord(rk+(pl+n2w 0))%w;ValWord(rl-pl)%w;ValWord ptr;ValWord size]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_create_branch_from_two_leaves")=Some(List.map(fun k=>(strlit k,One))["k1";"l1";"v1";"vl1";"k2";"l2";"v2";"vl2"],(split_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(F1:YcLW en h hp live kinds(strlit "k1")(strlit "l1")(strlit "v1")(strlit "vl1")).
{ exists(ek+pl)%w,(el-pl)%w,oldp,oldsz;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcLe s h hp live kinds ek el pl Old B1)]]]]. }
assert(F2:YcLW en h hp live kinds(strlit "k2")(strlit "l2")(strlit "v2")(strlit "vl2")).
{ exists(rk+pl)%w,(rl-pl)%w,ptr,size;unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exact(YcLe s h hp live kinds rk rl pl Incoming B2)]]]]. }
destruct(YcLZ start en z h hp live kinds val M B Enter Pool F1 F2 Run)as(-> &next&more&ks&Post&Live&ChildKind&Grow&Keep).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "ek")ek/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(X&Y&Z).
destruct(Ycax start after u h next more ks ek pl hp ret M B Site Post(Keep ek pl(YcLd s h hp live kinds ek el pl Old B1))Live X Y Z End)as(r&k&R&nh&final&tags&Pf&Member&Kr&Grow2&Keep2).
exists r,k;split;[exact R|exists nh,final,tags;split;[exact Pf|split;[exact Member|split;[exact Kr|split]]]].
- intros n In;destruct(Grow n In)as(V1&K1);destruct(Grow2 n V1)as(V2&K2);split;[exact V2|congruence].
- intros a l Buf;exact(Keep2 _ _(Keep _ _ Buf)).
Qed.
End QaRH.
Module QaRI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qs0 QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QLW QaMQ Qa6H Qa6G QaMR QaRH QaPl.
Theorem Ycaz {F}(start s t:state 64 F)h hp live kinds ek el rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y3A s ->YdA s h hp live kinds ->YeC s h hp live kinds ek el ->YeC s h hp live kinds rk rl ->Ya s(strlit "ek")ek ->Ya s(strlit "el")el ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Y3A,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YIK s t h hp live kinds r k.
Proof.
intros M B At Pool Old Incoming Ek El Rk Rl V VL E.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&u&Args&Look&Enter&Run&_&Site&End& ->).
pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YPG(strlit "common_prefix_length")eq_refl vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Obs.
change(extra.OPT_MMAP(eval s)[Var Local(strlit "ek");Var Local(strlit "el");Var Local(strlit "rk");Var Local(strlit "rl")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Ek,El,Rk,Rl in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Qa6H.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")el/\Ya en(strlit "bl")rl)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb1O en z el rl val C(proj1 Al)(proj2 Al)Run)as(pl& -> &B1&B2).
lazymatch type of End with evaluate(_,?st)=_=>set(after:=st)in*end.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&BE&_).
destruct(YSo s after h hp live kinds(f_equal fst Obs)(f_equal snd Obs)D BE)as(P&K).
assert(Params:Ya after(strlit "ek")ek/\Ya after(strlit "el")el/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Params as(X&Y&U&V0&Z&P0&L0).
destruct(Ycay start after u h hp live kinds ek el rk rl pl ptr size ret M B Site(P Pool)(K _ _ Old)(K _ _ Incoming)X Y U V0 Z P0 L0 B1 B2 End)as(r&kind&R&nh&more&ks&Pf&In&Kind&Grow&Keep).
exists r,kind;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact In|split;[exact Kind|split;[exact Grow|intros a l Buf;exact(Keep _ _(K _ _ Buf))]]]]].
Qed.
End QaRI.
Module QaRJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QZs Q84 Q61 QRE QaMG.
Theorem Ycb0 {F}(s t:state 64 F)h hp live kinds node offsets p outcome:YdA s h hp live kinds ->live node -> (forall off,List.In off offsets ->off+8<=Yc6(kinds node) /\(Yu4(kinds node) ->off<>32/\off<>40)) ->evaluate(p,s)=(outcome,t) ->globals t=globals s ->holds(Ylx kinds live)(memory t) ->Ywz(YcLJ node offsets)(memory s)(memory t) ->YdA t h hp live kinds/\forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l.
Proof.
intros(out&dst&sec&P&O&D&Room&Low&Idx&Above&Sec&Blocks&Graph&Paths&Keys)In Off Run G Post W.
pose proof(w2n_lt hp)as Lim.
assert(InNode:forall a,YcLJ node offsets a ->YxJ live kinds a).
{ intros a(i&I& ->);destruct(Off i I)as(Size&Safe);exact(proj1(YcKT live kinds(w2n hp)node i ltac:(lia)Blocks In Size Safe)). }
split.
- destruct(YcLK s t(w2n hp)(w2n h+16)kinds live node offsets p outcome ltac:(lia)Blocks In Off Paths Keys Run W)as(New&High).
exists out,dst,sec;rewrite G;split;[exact P|split;[exact O|split;[exact D|split;[exact Room|split;[exact Low|split;[exact Idx|split;[exact Above|]]]]]]].
split;[|exact(conj Blocks(conj Post(conj New High)))].
rewrite W;[exact Sec|intro Touch;destruct(InNode _ Touch)as(x&Ix&Le&_);specialize(Above x Ix);rewrite Yq in Le by lia;lia].
- intros k l((Slice&Disj) &Lower);split;[split;[|exact Disj]|exact Lower].
destruct Slice as[Zero|Data];[left;exact Zero|right].
apply(YcFv s t p outcome k l(w2n hp)(YcLJ node offsets)Run Data W);intros a Byte Touch;exact(Disj a Byte(InNode a Touch)).
Qed.
End QaRJ.
Module QaRK.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QaLC Qwu QaMG QaRJ QaPl QRE.
Theorem Ycb1 {F}(s t:state 64 F)h hp live kinds n ptr len ret:code s=Yi ->YdA s h hp live kinds ->live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->evaluate(YQI,s)=(Some(panSem.Return ret),t) ->ret=ValWord n/\YIK s t h hp live kinds n leaf_block.
Proof.
intros C Pool In K Nd P L E;pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&Graph&_).
pose proof(w2n_lt hp)as Limit;pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Yc6]in Fit.
destruct(YcJ3 s t(w2n hp)kinds live n ptr len ret C ltac:(lia)Blocks In K Graph Nd P L E)as(R&G&Post).
destruct(YcJ4 s t n ptr len ret C Nd P L E)as(_&_&Frame).
assert(Offs:forall off,List.In off[48;56] ->off+8<=Yc6(kinds n) /\(Q61.Yu4(kinds n) ->off<>32/\off<>40)).
{ intros off[<-|[<-|[]]];rewrite K;split;[cbn;lia|intros;split;discriminate|cbn;lia|intros;split;discriminate]. }
assert(W:QaQ.Ywz(YcLJ n[48;56])(memory s)(memory t)).
{ intros a No;apply Frame;intro Eq;apply No;[exists 48|exists 56];split;[cbn;tauto|exact Eq|cbn;tauto|exact Eq]. }
destruct(Ycb0 s t h hp live kinds n[48;56]YQI _ Pool In Offs E G Post W)as(Pt&Keep).
split;[exact R|exists hp,live,kinds;split;[exact Pt|split;[exact In|split;[exact K|auto]]]].
Qed.
End QaRK.
Module QaRL.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr Q61 QaLx QRE QaMQ QaMR QB3 QaMX Qwu QaRI QaRK QaPl.
Theorem Ycb2 {F}(start s t:state 64 F)h hp live kinds node rk rl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__insert_into_leaf)s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->YeC s h hp live kinds rk rl ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(Yh guestFn__insert_into_leaf,s)=(Some(panSem.Return ret),t) ->exists r k,ret=ValWord r/\YIK s t h hp live kinds r k.
Proof.
intros M B At Pool In Kind Nz Incoming N Rk Rl V VL E.
pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&Paths&High).
pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag.
destruct(memory s(node+n2w 32)%w)as[ek]eqn:K;destruct(memory s(node+n2w 40)%w)as[el]eqn:L.
assert(Path:Yu4(kinds node))by(left;exact Kind).
assert(Old:YeC s h hp live kinds ek el)by(split;[eapply YcKa;eassumption|exact(High node In Path ek el K L)]).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&u&A&_&At1&E1& ->).
pose proof(YxK s node 32 ek v N K A)as ->.
set(a:=set_var(strlit "ek")(ValWord ek)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 E1)as(v&z&A2&_&Site&Run& ->).
pose proof(YxK a node 40 el v Na L A2)as ->.
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ls:Ya en(strlit "node")node/\Ya en(strlit "ek")ek/\Ya en(strlit "el")el/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 9. }
destruct Ls as(Nd&Ek&El&X&Y&P&Ln).
change(evaluate(Seq YQI Y3A,en)=(Some(panSem.Return ret),z))in Run.
change(reached QG.entry_call start(Seq YQI Y3A)en)in Site.
pose proof(YN _ _(proj1 M)_ _ Site)as C.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YQI,en))as[[r|]mid]eqn:Probe.
- injection Run as -> <-;exists node,leaf_block;exact(Ycb1 en mid h hp live kinds node ptr size ret C Pool In Kind Nd P Ln Probe).
- destruct(YcLx en mid C Probe)as(Mem&G&Loc).
pose proof(evaluate_invariants _ _ _ _ Probe)as(D&_&BE&_).
destruct(YSo en mid h hp live kinds Mem G D BE)as(PoolAfter&KeyAfter).
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Probe))as Next.
assert(Args:Ya mid(strlit "ek")ek/\Ya mid(strlit "el")el/\Ya mid(strlit "rk")rk/\Ya mid(strlit "rl")rl/\Ya mid(strlit "vptr")ptr/\Ya mid(strlit "vlen")size)by(unfold Ya;rewrite Loc;auto 7).
destruct Args as(X1&Y1&X2&Y2&V1&V2).
destruct(Ycaz start mid z h hp live kinds ek el rk rl ptr size ret M B Next(PoolAfter Pool)(KeyAfter _ _ Old)(KeyAfter _ _ Incoming)X1 Y1 X2 Y2 V1 V2 Run)as(r&tag&R&nh&more&ks&Pf&Member&Kr&Grow&Keep).
exists r,tag;split;[exact R|exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact Kr|split;[exact Grow|intros a0 l Buf;exact(Keep _ _(KeyAfter _ _ Buf))]]]]].
Qed.
End QaRL.
Module QaRM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaC QgM.
Import QaX QAT QbX QAr QRE QR5 QgM Qa6E QSg Quu QaRL QaPl QaMZ.
Lemma Ycb3 {F}(start s t:state 64 F)h hp live kinds node dst x y vp vl rk rl ptr size:let args:=[Var Local(strlit "node");x;y;vp;vl]in let call:=panLang.Call(Some(Some(Local,dst),None))(strlit "_insert_into_leaf")args in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start call s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds rk rl ->eval s x=Some(ValWord rk) ->eval s y=Some(ValWord rl) ->eval s vp=Some(ValWord ptr) ->eval s vl=Some(ValWord size) ->evaluate(call,s)=(None,t) ->exists r tag,Ya t dst r/\YIK s t h hp live kinds r tag.
Proof.
intros args call M B At Pool In Kind Nz N Buf X Y V VL E.
destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&L&Run& ->).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|eapply YB6;exact E]]]. }
unfold args in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "node")))with(FLOOKUP(locals s)(strlit "node"))in Args;rewrite N in Args.
rewrite X,Y,V,VL in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_insert_into_leaf")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen"],(Yh guestFn__insert_into_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _(proj1 M)_ _ At),D in L;destruct(_&&_)%bool eqn:Sh in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Params:Ya en(strlit "node")node/\Ya en(strlit "rk")rk/\Ya en(strlit "rl")rl/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct Params as(Nd&K&Ln&P&Sz).
destruct(Ycb2 start en z h hp live kinds node rk rl ptr size v M B Site Pool In Kind Nz Buf Nd K Ln P Sz Run)as(r&tag& -> &Post).
exists r,tag;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Post].
Qed.
Theorem Ycb4 {F}(start s t:state 64 F)h hp live kinds node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqt s ->YdA s h hp live kinds ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds(key+level)%w(len-level)%w ->Yk0 s key len level ptr size ->evaluate(Yqt,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YIK s t h hp live kinds r tag/\ (forall k w,k<>strlit "r" ->k<>strlit "k" ->Ya s k w ->Ya t k w).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 1)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yqt in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ynk _ _ _ _ G)in E;destruct(YwI _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 1)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(YxK s node 0(n2w 1)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 1))by reflexivity.
destruct(YcHD en x(n2w 1)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya5 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(YcLz en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 1))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 1)(n2w 1)Ku)as Test;rewrite(Yrw _ _ _ _ Test)in Choice.
pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run _ _ _ u _ Test))as Call.
assert(Args:Yk0 u key len level ptr size).
{ unfold Yk0,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(Uk&Ul&Ue&Uv&Uvl).
assert(X:eval u(Op asm.Add[Var Local(strlit "key");Var Local(strlit "level")])=Some(ValWord(key+level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Uk,Ue;cbn;rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Y:eval u(Op asm.Sub[Var Local(strlit "klen");Var Local(strlit "level")])=Some(ValWord(len-level)%w))by(cbn[eval extra.OPT_MMAP];rewrite Ul,Ue;reflexivity).
destruct(Ycb3 start u z h hp live kinds node(strlit "r")_ _ _ _ _ _ ptr size M B Call Post In Kind Nz Nu(KeepBuf _ _ Buf)X Y Uv Uvl Choice)as(r&tag&R&nh&more&ks&Pf&Member&KindR&Grow&Bf).
exists r,tag;split;[apply YcJ;[discriminate|exact R]|split].
{ exists nh,more,ks;split;[exact Pf|split;[exact Member|split;[exact KindR|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]. }
intros k w Kr Kk H;apply YcJ;[congruence|].
destruct(YqI _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&fin&_&_&_& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End QaRM.
Module QaRN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QaN QgM.
Import QaX QAT QbX QgM Qa6F Qns QdH QbC QaMZ QcN QRE QAr QaRA QaR0 Q8T QaRF QaRM QaPM QaMP.
Theorem Ycb5 {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live root ->live node ->kinds node=leaf_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YZ8 live kinds slot ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(Ydi,s)=(None,t) ->Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")root/\path_returned_root t h root/\YcO t hdr.
Proof.
intros M Base At Pool In Member Kind Nz Node Slot Root Parent Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(YcLe s h hp live kinds key len level Buf Bound)as Suffix.
destruct(Ycb4 start en z h hp live kinds node key len level ptr size M Base Site Pool Member Kind Nz Nd Suffix Args Choice)as(r&tag&R& (nh&more&ks&Pz&Fresh&_&Grow&_) &Loc).
pose proof(YcXb start en z h hp live kinds node key len level ptr size hdr M Base Site Pool Member Kind Nz Nd Suffix Args Low Table Choice)as Tz.
assert(Sz:Ya z(strlit "slot")slot/\Ya z(strlit "result")root/\Ya z(strlit "go")(n2w 0)).
{ split;[apply Loc;[discriminate|discriminate|]|split;apply Loc;[discriminate|discriminate| |discriminate|discriminate|]];unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Sz as(Sl&Rs&Off).
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
destruct(Ycan z fin h nh more ks hdr slot r C Pz Tz Low(Ycav _ _ _ _ _ Grow Parent)(or_intror Fresh)Sl R Tail)as(Pf&Tf&_&Result&_).
assert(Done:Ya fin(strlit "go")(n2w 0))by(unfold Ya;rewrite(Ybg(strlit "go")YUl eq_refl _ _ _ Tail I);exact Off).
split;[repeat(apply YcJ;[discriminate|]);exact Done|split;[repeat(apply YcJ;[discriminate|]);exact(Result _ Rs)|split;[apply Y3Y;exists nh,more,ks;exact(conj Pf(or_intror(proj1(Grow root In))))|exact Tf]]].
Qed.
End QaRN.
Module QaRO.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QgM.
Import QaX QAT QaO QbX QAr QRE QgV.
Import QaMR QaPm QaPn QaRA QaR0 QaQy Qa6F QaFj QaRF.
Definition insertion_parent(live:word 64->Prop)(kinds:word 64->trie_block_kind)(root slot:word 64):=slot=n2w 0 \/(live root/\YZ8 live kinds slot).
Lemma Ycb6 live kinds more ks root slot: (forall n,live n ->more n/\ks n=kinds n) ->insertion_parent live kinds root slot ->insertion_parent more ks root slot.
Proof. intros Grow[Z|(In&S)];[left;exact Z|right;split;[exact(proj1(Grow root In))|eapply Ycav;eassumption]]. Qed.
Theorem Ycb7(track:bool) {F}(s t:state 64 F)h hp live kinds hdr root slot r:code s=Yi ->YdA s h hp live kinds ->(YkA track)s hdr ->w2n hdr<=w2n h ->insertion_parent live kinds root slot ->live r ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->Ya s(strlit "r")r ->evaluate(YUl,s)=(None,t) ->exists pub,live pub/\Ya t(strlit "result")pub/\YdA t h hp live kinds/\(YkA track)t hdr/\ (forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ (memory s slot=panSem.Word r \/slot=n2w 0 ->forall a,memory t a=memory s a) /\ forall next child,Ya s(strlit "next_slot")next ->Ya s(strlit "next_node")child ->Ya t(strlit "slot")next/\Ya t(strlit "node")child.
Proof.
intros C Pool T Low[->|(In&Par)]Live Sl R0 R E.
- destruct(Yca3 s t r C Sl R E)as(Res&Mem&Gl&Sel);pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_).
destruct(YSo s t h hp live kinds Mem Gl D BE)as(Pt&Bt).
exists r;split;[exact Live|split;[exact Res|split;[exact(Pt Pool)|split;[apply((Y84 track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Bt|split;[intros;rewrite Mem;reflexivity|exact Sel]]]]]].
- destruct((Ycam track)s t h hp live kinds hdr slot r C Pool T Low Par(or_intror Live)Sl R E)as(Pt&Tt&Buf&Root&Cell&Away&Sel).
exists root;split;[exact In|split;[exact(Root _ R0)|split;[exact Pt|split;[exact Tt|split;[exact Buf|split;[|exact Sel]]]]]].
intros[Before|Zero]a;[destruct(decide(a=slot))as[->|Ne];[congruence|exact(Away _ Ne)]|].
unfold Y02 in*;subst slot;pose proof E as Run;rewrite insertion_tail_shape in Run;destruct(Ya5 _ _ _ _ Run)as(u&Put&Rot).
unfold Y02 in Put;pose proof(branch_guard s _(n2w 0)(n2w 0)Sl)as G;rewrite(Yrw _ _ _ _ G)in Put;rewrite(YMR _ _ _ _ _ R Put)in Rot;rewrite(Ybuj _ _ Rot);reflexivity.
Qed.
Definition Ycb8 {F} := @Ycb7 true F.
End QaRO.
Module QaRP.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QAr QRE QgV.
Import QaMR QaPm QaPn QaFk QaLe QaLm Qaj Qdb Qa6I QaR0.
Theorem Ycb9(track:bool) {F}(s t:state 64 F)h hp live kinds hdr node:code s=Yi ->YdA s h hp live kinds ->(YkA track)s hdr ->live node ->kinds node=extension_block ->Ya s(strlit "node")node ->evaluate(Yb1U,s)=(None,t) ->let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in YdA t h hp live kinds/\(YkA track)t hdr/\(forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\ Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\ YfX live child/\YZ8 live kinds slot/\memory t=memory s/\globals t=globals s.
Proof.
intros C Pool T In Kind N E slot child.
pose proof E as Setup;rewrite(proj1 checked_child_setups)in Setup.
destruct(YcK2 false _ s t node slot N(Ybj s _ node(n2w 48)N)Setup)as(S&V).
destruct(Ybup false _ s t node N Setup)as(Mem&R&_).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj2(Graph node In))as Ch;rewrite Kind in Ch.
pose proof(YgH no_reads(@Yh3 F)Yb1U eq_refl s t None C E)as Obs;pose proof(f_equal snd Obs:globals t=globals s)as Gl.
pose proof(evaluate_invariants _ _ _ _ E)as(D&_&BE&_);destruct(YSo s t h hp live kinds Mem Gl D BE)as(P&Buf).
split;[exact(P Pool)|split;[apply((Y84 track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]|split;[exact Buf|split;[exact R|split;[exact(YcKG s t E)|split;[exact S|split;[exact V|split;[exact Ch|split;[exists node;split;[exact In|left;auto]|exact(conj Mem Gl)]]]]]]]]].
Qed.
Definition YcbA {F} := @Ycb9 true F.
End QaRP.
Module QaRQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX Q0W QgM.
Import asm.
Import QaLn QLW QB3 Q0W QAT QaLo QaPg QaMJ QaPl QcN QdS QRE QAr.
Definition YcbB {F}(start:state 64 F)h hdr:=forall s t hp live kinds br child rk rl seg sl pl ptr size ret,reached QG.entry_call start YcKI s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->YfX live child ->YeC s h hp live kinds seg sl ->YeC s h hp live kinds rk rl ->YcO s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcKI,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\YIK s t h hp live kinds br branch_block/\YcO t hdr.
Theorem YcbC {F}(start s t:state 64 F)h hp live kinds hdr node rk rl seg sl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->YcbB start h hdr ->reached QG.entry_call start YcKH s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->YeC s h hp live kinds rk rl ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n pl<w2n sl ->w2n pl<=w2n rl ->evaluate(YcKH,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\YIK s t h hp live kinds hp branch_block/\YcO t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Table Low N Rk Rl P V Pl Seg Size Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(x&last&Read&_&At1&Run1& ->).
pose proof(YxK s node 32 seg x N Seg Read)as ->.
set(a:=set_var(strlit "seg")(ValWord seg)s)in*.
assert(Na:Ya a(strlit "node")node)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At1 Run1)as(y&end2&Read2&_&At2&Run2& ->).
pose proof(YxK a node 40 sl y Na Size Read2)as ->.
set(b:=set_var(strlit "sl")(ValWord sl)a)in*.
assert(Nb:Ya b(strlit "node")node)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Na).
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At2 Run2)as(z&end3&Read3&_&At3&Run3& ->).
destruct(memory s(node+n2w 48)%w)as[child]eqn:Cell;pose proof(YxK b node 48 child z Nb Cell Read3)as ->.
set(c:=set_var(strlit "child")(ValWord child)b)in*.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At3 Run3)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&Shape&Site&Tail& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
change(lookup_code(code c)(strlit "node_new_branch")vs=Some(pc,(ls,rt)))in Look.
pose proof(YN _ _(proj1 M)_ _ At3)as Code;unfold lookup_code in Look;rewrite Code,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof Pool as(_&_&_&H0&_&_&Room&_&_&_&_&Blocks&Graph&_).
destruct(YN3 start en(Yh guestFn_node_new_branch)M B eq_refl Enter)as(base&Ptr&_&Cap&Al);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite H0 in Ptr;injection Ptr as<-.
destruct(YaGj en u hp val Code H0 Cap Al Alloc)as(_&_&_&Gl&Away).
assert(Tu:YcO u hdr)by(apply(YqT en u hdr hdr Table(N.le_refl _));[rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros addr _ H;apply Away;left;lia]).
destruct(YcLN start en u h hp live kinds val M B Enter Pool Alloc)as(-> &New&Keep).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")hp/\Ya after(strlit "child")child/\Ya after(strlit "seg")seg/\Ya after(strlit "sl")sl/\Ya after(strlit "rk")rk/\Ya after(strlit "rl")rl/\Ya after(strlit "pl")pl/\Ya after(strlit "vptr")ptr/\Ya after(strlit "vlen")size).
{ unfold after,c,b,a,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 10. }
destruct Loc as(Br&Ch&Se&Sl&K&L&Pf&Pt&Sz).
pose proof(YcY8 s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as SegB.
pose proof(proj2(Graph node In))as Edge;rewrite Kind in Edge;change(YfX live(theWord(memory s(node+n2w 48)%w)))in Edge;rewrite Cell in Edge;change(YfX live child)in Edge.
destruct(YcYG en u h hp live kinds _ branch_block Pool New Keep)as(nh&more&ks&Pu&BrLive&BrKind&Grow&Preserve).
assert(NewChild:YfX more child)by(destruct Edge as[Z|V1];[left;exact Z|right;exact(proj1(Grow child V1))]).
destruct(Suffix after fin nh more ks hp child rk rl seg sl pl ptr size ret Site Pu BrLive BrKind NewChild(Preserve _ _ SegB)(Preserve _ _ Buf)Tu Br Ch Se Sl K L Pf Pt Sz Short Rem Tail)as(R& (endhp&finlive&finks&Pfin&Mem&Rkind&Grow2&Last) &Tab).
split;[exact R|split;[exists endhp,finlive,finks;split;[exact Pfin|split;[exact Mem|split;[exact Rkind|split]]]|exact Tab]].
- intros n V1;destruct(Grow n V1)as(V2&K2);destruct(Grow2 n V2)as(V3&K3);split;[exact V3|congruence].
- intros k l Buffer;exact(Last _ _(Preserve _ _ Buffer)).
Qed.
End QaRQ.
Module QaRR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaO QbX QR5 QgM.
Import QaLl QaPl QaQG QaOT QAr QRE QcN.
Theorem YcbD {F}(start s t:state 64 F)h hp live kinds hdr seg pl br:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKF s ->YdA s h hp live kinds ->YeC s h hp live kinds seg pl ->live br ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "seg")seg ->Ya s(strlit "pl")pl ->Ya s(strlit "br")br ->evaluate(YcKF,s)=(None,t) ->exists r k,Ya t(strlit "r")r/\YIK s t h hp live kinds r k/\YcO t hdr.
Proof.
intros M B At Pool Buf In Tab Low Se Pl Br E.
let p:=eval hnf in YcKF in lazymatch p with If ?g ?yes ?no=>set(test:=g);set(alloc:=yes);set(direct:=no)end.
change(evaluate(If test alloc direct,s)=(None,t))in E.
pose proof E as Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval s test)as[[[w]| |]|]eqn:G;try discriminate Choice.
pose proof(reached_child _ _ _ _ _ _ At(branch_run test alloc direct s w G))as Side.
destruct(negb _)eqn:T in Choice,Side.
- destruct(YqI _ _ _ _ _ Choice)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Enter:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Side|eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact Choice]]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "seg");Var Local(strlit "pl");Var Local(strlit "br")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Se,Pl,Br in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "nib")seg/\Ya en(strlit "nlen")pl/\Ya en(strlit "child")br).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(N&L&C).
pose proof(YcWE start en z h hp live kinds seg pl br v hdr M B Enter Pool Buf N L C(or_intror In)Low Tab Run)as Tz.
destruct(YcZB start en z h hp live kinds seg pl br v M B Enter Pool Buf N L C(or_intror In)Run)as(-> &Pz&Keep).
exists hp,extension_block;split;[reflexivity|split;[apply(YcYG s _ h hp live kinds _ extension_block Pool Pz);exact Keep|exact Tz]].
- change(evaluate(Assign Local(strlit "r")(Var Local(strlit "br")),s)=(None,t))in Choice.
rewrite(YMR _ _ _ _ _ Br Choice);exists br,(kinds br);split;[reflexivity|split;[exists hp,live,kinds;auto 8|exact Tab]].
Qed.
End QaRR.
Module QaRS.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaC QgM.
Import QaX QAT QbX QgM.
Import QaLk QaLl.
Import asm.
Import QaLn QaRQ QaRR QaPl QaMP QaPg QRE QcN QAr.
Theorem YcbE {F}(start s t:state 64 F)h hp live kinds hdr node key len level seg sl pl ptr size:mapped start ->base_addr start=n2w sourceBase ->YcbB start h hdr ->reached QG.entry_call start YcKB s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->YeC s h hp live kinds key len ->YcO s hdr ->w2n hdr<=w2n h ->Ya s(strlit "node")node ->Ya s(strlit "key")key ->Ya s(strlit "level")level ->Ya s(strlit "klen")len ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")sl ->Ya s(strlit "pl")pl ->memory s(node+n2w 32)%w=Word seg ->memory s(node+n2w 40)%w=Word sl ->w2n level<=w2n len ->w2n pl<w2n sl ->w2n pl<=w2n len-w2n level ->evaluate(YcKB,s)=(None,t) ->exists r tag,Ya t(strlit "r")r/\YIK s t h hp live kinds r tag/\YcO t hdr.
Proof.
intros M B Suffix At Pool In Kind Buf Tab Low N K L Kl P V Se Sl Pl Seg Size Bound Prefix Remaining E.
let p:=eval hnf in YcKB in lazymatch p with DecCall _ _ _ ?args _=>set(es:=args)end.
change(evaluate(DecCall(strlit "br")One(strlit "_split_extension")es YcKF,s)=(None,t))in E.
pose proof(YHU _ _ _ _ _ s t E)as Tick.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&fin&Args&Look&Run&Wrap& ->).
assert(Call:QJ.entry_call s(strlit "_split_extension")es pc ls rt)by(exists vs;auto).
assert(Site:reached QG.entry_call start pc(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exact Call]).
unfold es in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite N,K,L,Kl,P,V,Pl in Args.
change(Some[ValWord node;ValWord(key+(level+n2w 0))%w;ValWord(len-level)%w;ValWord ptr;ValWord size;ValWord pl]=Some vs)in Args.
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "_split_extension")=Some(List.map(fun k=>(strlit k,One))["node";"rk";"rl";"vptr";"vlen";"pl"],(YcKH,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(A:Ya en(strlit "node")node/\Ya en(strlit "rk")(key+level)%w/\Ya en(strlit "rl")(len-level)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size/\Ya en(strlit "pl")pl).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split. }
destruct A as(Nd&Rk&Rl&Pt&Sz&Pf).
assert(Fit:w2n pl<=w2n(len-level)%w)by(rewrite word_sub_w2n by(apply WORD_LS;exact Bound);exact Remaining).
destruct(YcbC start en z h hp live kinds hdr node(key+level)%w(len-level)%w seg sl pl ptr size v M B Suffix Site Pool In Kind(YcLe s h hp live kinds key len level Buf Bound)Tab Low Nd Rk Rl Pt Sz Pf Seg Size Prefix Fit Run)as(-> & (nh&more&ks&Pz&BrIn&BrK&Grow&Keep) &Tz).
lazymatch type of Wrap with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(End:reached QG.entry_call start YcKF after)by(eapply reached_child;[exact At|eapply continuation_run;[exact Call|exact Run|reflexivity|reflexivity]]).
assert(Loc:Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl/\Ya after(strlit "br")hp).
{ unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(SegW&PlW&BrW);pose proof(YcY8 s h hp live kinds node seg sl Pool In(or_intror Kind)Seg Size)as Old.
destruct(YcbD start after fin h nh more ks hdr seg pl hp M B End Pz(Keep _ _(YcLd s h hp live kinds seg sl pl Old ltac:(lia)))BrIn Tz Low SegW PlW BrW Wrap)as(r&tag&R& (endhp&final&tags&Pfin&Mem&Kr&G2&K2) &Tfin).
exists r,tag;split;[apply YcJ;[discriminate|exact R]|split;[exists endhp,final,tags;split;[exact Pfin|split;[exact Mem|split;[exact Kr|split]]]|exact Tfin]].
- intros n Hit;destruct(Grow n Hit)as(A1&Eq);destruct(G2 n A1)as(A2&Eq2);split;[exact A2|congruence].
- intros a l Data;exact(K2 _ _(Keep _ _ Data)).
Qed.
End QaRS.
Module QaRT.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk QZ4 QZI Q43.
Import Qnl Qde.
Import QpZ QeO.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qq9.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QaRT.
Module QaRU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qad Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU Qeg.
Theorem YcbF {F}(s t:state 64 F)owner hp src frontier dst stop size stride later name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n dst ->w2n stop<=w2n hp<=w2n Yy ->record_offset later+8<=72 ->Yan s owner 8 src ->YJV s frontier src size stride ->YlI size ->w2n src+88<=w2n frontier ->YCS s owner dst stop later ->Ya s(strlit name)key ->evaluate(Yep 8 name,s)=(None,t) ->YCS t owner dst stop later.
Proof.
intros M G H Floor Before Gap Bound SlotOff Slot Live Width Sh(Field&Dh&Later)Key Mark.
destruct(Ymj s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YJV(Yj s)frontier src size stride)in Live;rewrite<-Entry in Live.
destruct Live as(ks&ns&ord&half&pos&next&Ready&Range&Count&Min&_&_&_&End).
pose proof Ready as((Lay&_) &_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Frame:forall base bytes,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp -> (w2n base+bytes<=w2n src \/w2n frontier<=w2n base) ->forall a,YD base bytes a ->memory t a=memory s a).
{ intros base bytes L S Hi Where a Own.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_).
refine(YbmY en fin src ks ns ord pos size stride cap next hp key(n2w 1)rv base bytes Me Hp ltac:(lia) (proj2 Bound)ltac:(unfold cap;lia)T K V _ L S Hi _ Call a Own).
- right;split;[exact Width|split;[exact Ready|repeat split;intros;lia]].
- unfold YoY,YU;destruct Where;repeat split;lia. }
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Mark)).
destruct Field as(D&WordAt);split.
- split;[rewrite Dom;exact D|]. unfold Yl;rewrite Frame with(base:=owner)(bytes:=72);try lia.
+exact WordAt.
+unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Dh|]. apply(YQC s t stop stop dst _ _ _ Later(N.le_refl _)Dom).
intros off Small;unfold Yl;apply(Frame dst 88);try lia.
+unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaRU.
Module QyI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qac Qad Qae Qcq QeZ QaT Qa0 Qc4 QaNH QaL Qq9 QeO Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qei QhU Qde.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QeO Qcq QaT Qde QfT Qae Qad Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qho QhU QiP.
Local Lemma YcbG {F}(s t:state 64 F)owner hp src frontier row name key:mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yn s hp ->88<=w2n owner ->w2n owner+72<=w2n src ->w2n frontier<=w2n hp<=w2n Yy ->record_offset row+8<=72 ->YCS s owner src frontier row ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->globals t=globals s/\Yan t owner(record_offset row)src/\ YJV t frontier src(record_key_size row)(record_stride row).
Proof.
intros M G H Floor Before Lim Off(Slot&Bound&Initial)Key Mark.
destruct(Ymj s t _ _ owner src key(proj1 M)G Slot Key Mark)as(en&fin&rv&T&K&V&Entry&Call&Exit).
change(YBI(Yj s)frontier src(record_key_size row)(record_stride row)YBT)in Initial;rewrite<-Entry in Initial.
destruct Initial as(ks&ns&ord&half&Lay&Head&Empty&Min&Ak&An&Ao&End&_).
set(cap:=2*half)in*.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hp:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(YbXP en fin src(n2w 1) (record_key_size row)(record_stride row)ks ns ord(n2w 0)cap(Word(n2w 1))rv Me T V Empty Head ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)Lay Call)as(Gl&Ready).
split;[change(globals(Yj t)=globals(Yj s));rewrite Exit,<-Entry;exact Gl|split].
- destruct Slot as(D&Field);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Mark));exact D|].
unfold Yl in*;rewrite<-Field.
change(memory(Yj t)(owner+n2w(record_offset row))%w=memory(Yj s)(owner+n2w(record_offset row))%w);rewrite Exit,<-Entry.
refine(YbmY en fin src ks ns ord(n2w 0) (record_key_size row)(record_stride row)cap(n2w 1)hp key(n2w 1)rv owner 72 Me Hp ltac:(lia) (proj2 Lim)ltac:(unfold cap;lia)T K V _ Floor ltac:(lia)ltac:(lia)_ Call _ _).
+left;split;[exact Empty|split;[exact Head|split;[change(1<=cap);unfold cap;lia|split;[change(0<cap);unfold cap;lia|exact Lay]]]].
+unfold YoY,YU;pose proof Lay as((Nlow&Nend&_) &Klow&Kend&_);repeat split;lia.
+unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists ks,ns,ord,half,(n2w 1),(n2w 2);split.
+change(Yxu(Yj t)src ks ns ord(record_key_size row)(record_stride row)cap(n2w 1)(n2w 2)).
rewrite Exit;exact(YbdM fin src ks ns ord(record_key_size row)(record_stride row)cap ltac:(unfold cap;lia)Ready).
+change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1:word 64))with 1;unfold cap in*;repeat split;assumption||lia.
Qed.
Local Lemma YcbH {F}(start sys mid mark after:state 64 F)target:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->exists owner hp src frontier,mapped after/\ 88<=w2n owner/\ w2n owner+72<=w2n src/\ w2n src+88<=w2n frontier/\ w2n hp<=w2n Yy/\ FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner) /\Yn after hp/\ Yan after owner 8 src/\YJV after frontier src 20 24/\ forall later,List.In later(List.tl tx_rows) ->record_offset later+8<=72 ->exists tab stop,YCS after owner tab stop later/\w2n frontier<=w2n tab/\w2n stop<=w2n hp.
Proof.
intros M B Root New E Key Mark.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YPJ start sys mid M B At New)as(owner&hp&Low&Step&Ts&Hp&Al&Limit&Rows).
pose proof(YI _ _ _ _ New(path_mapped _ _ _ _ M Root))as Mm.
change(records_in_order(Yj mid)owner(Yac owner(n2w 72))hp tx_rows)in Rows;rewrite<-E in Rows.
destruct Rows as(src&frontier&Start&Src&Up&More).
assert(G:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj mark))(strlit "ts")=Some(ValWord owner)) ;rewrite E;exact Ts).
assert(H:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite E;exact Hp).
assert(Map:mapped mark)by(change(mapped(Yj mark));rewrite E;exact Mm).
destruct(YcbG mark after owner hp src frontier(Build_record_table 8 20 24 32) "addr" target Map G H Low ltac:(lia)ltac:(lia)ltac:(cbv[record_offset];lia)Src Key Mark)as(Gl&SourceSlot&Live).
exists owner,hp,src,frontier;pose proof(proj1(proj2 Src))as Sh;split;[exact(YI _ _ _ _ Mark Map)|split;[exact Low|split;[lia|split;[exact Sh|split;[lia|]]]]]. split;[rewrite Gl;exact G|split;[unfold Yn;rewrite Gl;exact H|split;[exact SourceSlot|split;[exact Live|]]]].
intros later Member Off;destruct(YcRs _ _ _ _ _ later Member More)as(tab&stop&Gap&Dst&Bound).
destruct(YcQg mark after owner hp src frontier tab stop(Build_record_table 8 20 24 32)later "addr" target Map G H Low ltac:(lia)Gap(conj Bound(proj2 Limit))Off Src Dst Key Mark)as(_&Later).
exists tab,stop;auto.
Qed.
End QyI.
Module QaRV.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj.
Import Qha QgV Qkl Qkb Qab.
Import alignment.
Import QiP.
Import QmI Qok.
Import Qpi Qpj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QoC Qek Qp4 Qkk QZ4 QZI Q43.
Import Qnl Qde.
Import QpZ QeO.
Definition local_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qq9.
Local Abbreviation optional_tail:=(Yoe(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
End QaRV.
Module QP8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QiP Qeg QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QhU Qaj Qkk Qeu Qbe.
Definition YcbI {F}(s:state 64 F)owner tab stop:=FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) /\Yan s owner 40 tab/\ YJV s stop tab 52 56.
Lemma YcbJ {F}(s t:state 64 F)owner tab stop:Yt6 s owner tab stop ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->Yl t owner 40=Yl s owner 40 -> (forall off,off<=80 ->Yl t tab off=Yl s tab off) ->Yt6 t owner tab stop.
Proof.
intros(Ts& (Dom&Field) &Fit&Table)Gl Addr Slot Header;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Addr;exact Dom|exact(eq_trans Slot Field)].
- split;[exact Fit|exact(YQC s t stop stop tab _ _ _ Table(N.le_refl _)Addr Header)].
Qed.
Lemma YcbK {F}(s t:state 64 F)owner tab stop:Yt6 s owner tab stop ->Yx t=Yx s ->memaddrs t=memaddrs s ->Yt6 t owner tab stop.
Proof.
intros R Data Dom;injection Data as Mem Gl;apply(YcbJ s t _ _ _ R);unfold Yl;intros;congruence.
Qed.
Lemma YcbL {F}(s t:state 64 F)owner tab stop:YcbI s owner tab stop ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YcbI t owner tab stop.
Proof.
intros(Ts& (D&Sl) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)Data Dom Endian.
injection Data as Mem Gl;split;[rewrite Gl;exact Ts|split].
- split;[rewrite Dom;exact D|unfold Yl in*;rewrite Mem;exact Sl].
- exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Ybmg s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold YlI;lia)Dom Endian);intros;rewrite Mem;reflexivity.
Qed.
Lemma YcbM {F}(s t:state 64 F)owner tab stop buf val:mapped s ->Yt6 s owner tab stop ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->w2n owner+72<=w2n tab ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return val),t) ->Yt6 t owner tab stop.
Proof.
intros M R Buf Below Gap E;destruct(YjU s t buf val(proj1 M)Buf ltac:(pose proof(w2n_lt owner);lia)E)as(G&Keep).
pose proof(proj1(proj2(proj2 R)))as Fit.
apply(YcbJ s t owner tab stop R);[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))| |].
- unfold Yl;apply Keep;right;rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
- intros off Small;unfold Yl;apply Keep;right;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QP8.
Module Qu2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qax Qad Qae QQ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QCa QDE Qda QbC QaB.
Definition Yg7:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_empty")[]:prog 64.
Definition YrW:=Cmp asm.Equal(loc "a")(Const(n2w 1)):exp 64.
Lemma YxI:Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If YrW Yg7 panLang.Skip)(panLang.Return(loc "a"))).
Proof. reflexivity. Qed.
Lemma YcbN {F}(s t:state 64 F)hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yg7,s)=(None,t) ->forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Map Hp Lim Run;unfold Yg7 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Run;rewrite(proj1 Map),Fn in Run;destruct(_&&_)%bool in Run;[|discriminate Run].
cbn[list.LENGTH list.MAP list.ZIP]in Run;destruct(clock s=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(?p,?en)]=>destruct(evaluate(p,en))as[[r|]z]eqn:E in Run end;try destruct r;try discriminate Run.
destruct(negb _)in Run;[discriminate Run|];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
lazymatch type of E with evaluate(_,?st)=_=>exact(YZZ st z hp _ Map Hp Lim E)end.
Qed.
Theorem YcbO {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args/\ lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\ forall a,w2n a<w2n hp ->memory t a=memory z a.
Proof.
intros Map Hp Lim Run;rewrite YxI in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&z&last&A&L&Get&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- _<-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
destruct(YbWM(w2n hp)(strlit "get_account_optional")eq_refl args _ ls _ L(dec_clock s)z _ Map ltac:(exists hp;split;[exact Hp|lia])Get)as(cur&H&Lo&Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaG(If YrW Yg7 panLang.Skip)_ _ _ _ eq_refl Tail)as(u&Test&End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _<-|discriminate End].
destruct(YrC _ _ _ _ Test)as[(flag&_&_&Call)| ->];[|intros;reflexivity].
intros a Old;apply(YcbN b u cur(YI _ _ _ _ Get Map)H Hi Call);lia.
Qed.
End Qu2.
Module Qjp.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag Qav Qdc ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QkH Qbs Qd4 Qc1 QdR QbB.
Example nibble_key_checked:List.forallb(entry_ok YaF YsS)(functions guestAst)=true/\ keeps_key YaF YsS YGr=true/\ keeps_key YaF YsS Ybk=true/\ List.forallb(YaD YbjD YI1)(functions guestAst)=true/\ List.forallb(YaD YbjD Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcbP {F} a b(s u:state 64 F):code s=Yi ->YbjD(Seq a b)=false ->excludes_site YbjD YI1 a=true ->reached(Seq a b)s Ybk u ->exists t,evaluate(a,s)=(None,t) /\reached b t Ybk u.
Proof.
intros C Off Clean Path;assert(Mark:YbjD Ybk=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _(proj1(proj2(proj2(proj2 nibble_key_checked))))_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
End Qjp.
Module QaRW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX QfM QZJ Qdx Qag Ql1 Qu2 QaM QJ.
Import extra.
Definition YcbQ:=Eval vm_compute in grow_preparation 18[strlit "get_account"].
Definition YcbR f:=existsb(fun g=>bool_decide(f=g))YcbQ.
Example account_ts_frame:forallb(Qag.entry_ok(strlit "ts")YcbR)(functions guestAst)=true/\ keeps_key(strlit "ts")YcbR(Yh guestFn_get_account)=true/\ keeps_key(strlit "ts")YcbR(Yh guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YcbS {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->exists args ls val z,extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args/\ lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\ evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ forall owner tab stop,w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->Yt6 z owner tab stop ->Yt6 t owner tab stop.
Proof.
intros M H Hi Run;destruct(YcbO s t hp ret M H Hi Run)as(args&ls&val&z&A&L&Get&Frame).
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
intros owner tab stop O T(Ts&Slot&Fit&Table).
destruct account_ts_frame as(Closed&Full&Opt).
assert(Dom:memaddrs t=memaddrs z)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj1(evaluate_invariants _ _ _ _ Get));reflexivity).
split.
- rewrite(Yao _ _ Closed(Yh guestFn_get_account,s) (proj1 M)Full _ _ Run).
rewrite(Yao _ _ Closed(Yh guestFn_get_account_optional,set_locals ls(dec_clock s)) (proj1 M)Opt _ _ Get)in Ts;exact Ts.
- split;[split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite Frame;[exact(proj2 Slot)|change(w2n(owner+n2w 40)%w<w2n hp);rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|split;[exact Fit|]].
apply(YQC z t stop stop tab _ _ _ Table(N.le_refl _)Dom).
intros off Small;unfold Yl;rewrite Frame;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QaRW.
Module QaRX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QZ Qa2 Qax Qa7 Qad Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import Qlg QeM Qae Qa9z QdS Qad.
Local Opaque evaluate Yi.
Import QP8 QfM Qkk QaT Qaa Qeg Qnl QU.
Theorem new_environment_heap_prefix {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\ret=ValWord m/\ (w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 200)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yvs _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as<-.
apply YOg in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,Y0m in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbSc st z m 200 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
Local Definition ctor(env:bool):=(if env then Yh guestFn_te_new else Yh guestFn_msg_new).
Lemma YcbT {F}(s t:state 64 F) (hp owner tab stop:word 64):FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->w2n stop<=w2n hp -> (Yt6 s owner tab stop \/YcbI s owner tab stop) ->Yt6 t owner tab stop \/YcbI t owner tab stop.
Proof.
intros G Dom Byte Same O T S Row.
assert(Slot:Yl t owner 40=Yl s owner 40)by(unfold Yl;apply Same;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
destruct Row as[Empty|(Ts& (D&Field) &ks&ns&ord&half&pos&next&Ready&Bound&Count&Min&Ak&An&Ao&End)].
- left;apply(YcbJ s t owner tab stop Empty G Dom Slot);intros off Small.
unfold Yl;apply Same;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[rewrite G;exact Ts|split;[split;[rewrite Dom;exact D|exact(eq_trans Slot Field)]|]].
exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(Ybmg s t tab ks ns ord 52 56 7(2*half)pos next Ready(proj2 Bound)Ak eq_refl ltac:(unfold YlI;lia)Dom Byte).
intros seg len a Member(Low&High);pose proof Ready as((Lay&_) &_).
pose proof(table_segments_fit s tab ks ns ord pos 52 56(2*half)stop Lay End seg len Member);apply Same;lia.
Qed.
End QaRX.
Module QaRY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qa0M.
Open Scope N_scope.
Import Qa0c Qa0b Qk9.
Local Opaque evaluate.
Import Qa2d.
Lemma YcbU {F} bs(s:state 64 F)p i n:Ya s(strlit "p")p ->Ya s YEt i ->Ya s(strlit "n")n ->w2n i+N.of_nat(List.length bs)<=w2n n ->length_bytes s p i bs ->YaUY bs=n2w 0 ->checks s(While(fst zero_parts) (snd zero_parts)) (fun _=>False) (fun v=>v=ValWord(n2w 0)).
Proof.
revert s i;induction bs as[|b rest IH];intros s i P I L Bound Bytes Nonzero r t E;change(fst zero_parts)with(Cmp Lower(Var Local YEt) (Var Local(strlit "n")):exp 64)in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;assert(G:eval s(Cmp Lower(Var Local YEt) (Var Local(strlit "n")))=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- discriminate Nonzero.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))<=w2n n)in Bound;rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i<? w2n n)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as[Byte Rest];rewrite(YaUZ(dec_clock s)p i b P I Byte)in E.
destruct(decide(b=n2w 0))as[Z|NZ].
+set(u:=set_var YEt(ValWord(YaB2 i)) (dec_clock s))in*.
eapply(IH u(YaB2 i));[| | | | | |exact E].
*unfold u,Ya,YEt;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
*unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
*unfold u,Ya,YEt;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
*unfold YaB2,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by(pose proof(w2n_lt n);lia);lia.
*eapply(YaB3 s);[reflexivity|reflexivity|reflexivity|exact Rest].
*subst b;exact Nonzero.
+injection E as<- <-;reflexivity.
Qed.
Theorem YcbV {F} (s t:state 64 F)p n bs v:Ya s(strlit "p")p ->Ya s(strlit "n")n ->N.of_nat(List.length bs)<=w2n n ->length_bytes s p(n2w 0)bs ->YaUY bs=n2w 0 ->evaluate(zero_bytes,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 0).
Proof.
intros P L Width Bytes Nonzero E.
assert(H:checks s zero_bytes(fun _=>False) (fun x=>x=ValWord(n2w 0))).
{ apply Ya84;intros i[= <-];apply Ya7z.
set(st:=set_var YEt(ValWord(n2w 0))s).
assert(V:Ya st(strlit "p")p/\ Ya st YEt(n2w 0) /\ Ya st(strlit "n")n).
{ unfold st,Ya,YEt;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(P' &I&L');intros r u R;pose proof(YcbU bs st p(n2w 0)n P' I L' Width(YaB3 s st _ _ _ eq_refl eq_refl eq_refl Bytes)Nonzero r u R)as Post.
destruct r as[res|];[destruct res;exact Post|];contradiction. }
exact(H _ _ E).
Qed.
End QaRY.
Module QaRZ.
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
Import QT QN QU QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QdI QcO Qab Qa2.
Lemma YcbW {F} (s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yl s msg 104=panSem.Word(n2w 0) ->evaluate(Yly,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Zero Run.
pose proof(Ybj s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in Run;cbn[Yly prologue Yh guestFn_frame_prologue body evaluate_body]in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(YazL s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in Run;injection Run as _<-;reflexivity. }
pose proof(YOd s _ _ _ Addr Dom Zero)as Read;unfold QU.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st)in Run;rewrite(evaluate_eqn(Seq x y))in Run end.
cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord(n2w 0:word 64)))in Run.
cbn in Run.
repeat first[rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run|rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run|rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run].
destruct(_<=?_)in Run;injection Run as _<-;reflexivity.
Qed.
End QaRZ.
Module QaRa.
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
Import QT QN QU QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ QdI QcO Qab Qa2 QaA3.
Definition YcbX:prog 64:=match Yly with Dec _ _ _(Seq(If _ b _)_)=>b|_=>panLang.Skip end.
Definition YcbY {F} (s:state 64 F)addr:=forall(entry last:state 64 F)rv,Yx entry=Yx s ->Ya entry(strlit "addr")addr ->evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma YcbZ {F} (s t:state 64 F)addr r:mapped s ->Ya s(strlit "ca")addr ->YcbY s addr ->evaluate(YcbX,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn[YcbX Yly prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbTC in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbTB entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
rewrite(Miss entry last v eq_refl eq_refl Run)in E.
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
lazymatch type of E with context[FLOOKUP(locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi"))with(Some(ValWord(n2w 0:word 64)))in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E;injection E as _<-;exact Safe.
Qed.
Import QaRZ Qdb.
Definition Ycba:prog 64:=match Yly with Dec _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Lemma Ycbb {F}:@Y59 F Ycba.
Proof. apply(YgH no_reads Yh3);reflexivity. Qed.
Lemma Ycbc {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yl s msg 104=panSem.Word addr ->YcbY s addr ->evaluate(Yly,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(YcbW s t msg r Msg Ca E). }
pose proof(Ybj s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Yly prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(YazL s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YOd s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycba in E;rewrite(evaluate_eqn(Seq a Ycba))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with YcbX in E end.
destruct(evaluate(YcbX,entry))as[o u]eqn:P in E.
pose proof(YcbZ entry u addr o M eq_refl Miss P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycba,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycbb u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End QaRa.
Module Q8s.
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
Import QT QN QU QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ QdI QcO Qab Qa2 QaA3 QaRa Qep QTP.
Definition Ycbd:=Cmp Equal(YjY(strlit "msg")168)(Const(n2w 0)).
Definition Ycbe:=match YcbX with DecCall _ _ _ _(If _(Seq a _)_)=>a|_=>Skip end.
Lemma Ycbf {F}(s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yl s msg 168=panSem.Word(n2w 1) ->evaluate(Ycbe,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Flag E.
change(evaluate(If Ycbd(Call(Some(None,None))(strlit "run_precompile")[Var Local(strlit "pi")])Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s Ycbd)as[[[w]| |]|]eqn:T;try solve[injection E as _<-;reflexivity].
assert(w=n2w 0).
{ unfold Ycbd in T;cbn[eval]in T.
destruct(eval s(YjY(strlit "msg")168))as[[[v]| |]|]eqn:R;try discriminate T.
destruct(YMg s _ _ v R)as(p&P&Read);unfold Ya in P,Msg;rewrite Msg in P;injection P as<-.
rewrite Flag in Read;injection Read as<-;now injection T. }
subst w;cbn in E;rewrite(evaluate_eqn Skip)in E;injection E as _<-;reflexivity.
Qed.
Definition Ycbg:=match YcbX with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma Ycbh {F}(s t:state 64 F)msg r:Ya s(strlit "msg")msg ->Yl s msg 168=panSem.Word(n2w 1) ->evaluate(Ycbg,s)=(r,t) ->Yx t=Yx s.
Proof.
intros Msg Flag E;change(evaluate(If(Cmp NotEqual(Var Local(strlit "pi"))(Const(n2w 0))) (Seq Ycbe(Return(Const(n2w 1))))Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G in E;try solve[injection E as _<-;reflexivity].
destruct(negb _)in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ycbe,s))as[[exit|]u]eqn:A in E;pose proof(Ycbf s u msg _ Msg Flag A)as Kept.
+injection E as _<-;exact Kept.
+rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _<-;exact Kept.
- rewrite evaluate_eqn in E;injection E as _<-;reflexivity.
Qed.
Import QaRZ.
Definition YUm {F}(s:state 64 F)addr:=forall(entry last:state 64 F)rv,Yj entry=Yj s ->Ya entry(strlit "addr")addr ->evaluate(Yh guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma Ycbi {F} (s t:state 64 F)addr msg r:mapped s ->Ya s(strlit "ca")addr ->Ya s(strlit "msg")msg ->(YUm s addr \/Yl s msg 168=panSem.Word(n2w 1)) ->evaluate(YcbX,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Ca Msg Flag E;rewrite evaluate_eqn in E;cbn[YcbX Yly prologue Yh guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval]in E.
rewrite Ca in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YbTC in E.
destruct(_&&_)%bool in E;[|injection E as _<-;reflexivity].
destruct(clock s=?0)in E;[injection E as _<-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_precompile_index,?st)]=>set(entry:=st)in E end.
destruct(evaluate(Yh guestFn_precompile_index,entry))as[out last]eqn:Run in E.
pose proof(YbTB entry last out(proj1 M)Run)as Safe.
destruct out as[res|];[destruct res|];try solve[injection E as _<-;exact Safe].
destruct(_&&_)%bool in E;[|injection E as _<-;exact Safe].
lazymatch type of E with context[evaluate(?b,?st)]=>change b with Ycbg in E;set(next:=st)in E end.
destruct(evaluate(Ycbg,next))as[q u]eqn:End in E;injection E as _<-.
destruct Flag as[Miss|Flag].
{ pose proof(Miss entry last v eq_refl eq_refl Run)as Value.
unfold next in End;rewrite Value in End;rewrite evaluate_eqn in End;cbn[Ycbg YcbX Yly prologue Yh guestFn_frame_prologue body evaluate_body eval set_var set_locals locals]in End.
rewrite FLOOKUP_UPDATE in End;cbn in End;rewrite(evaluate_eqn Skip)in End;injection End as _<-;exact Safe. }
refine(eq_trans(Ycbh next u msg q _ _ End)Safe).
- unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
- unfold Yl;change(memory last(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite(f_equal fst Safe:memory last=memory s);exact Flag.
Qed.
Lemma Ycbj {F} (s t:state 64 F)msg addr r:mapped s ->Ya s(strlit "msg")msg ->Yl s msg 104=panSem.Word addr -> (YUm s addr \/Yl s msg 168=panSem.Word(n2w 1)) ->evaluate(Yly,s)=(r,t) ->Yx t=Yx s.
Proof.
intros M Msg Ca Flag E;destruct(classical_dec(addr=n2w 0))as[->|Nz].
{ exact(YcbW s t msg r Msg Ca E). }
pose proof(Ybj s(strlit "msg")msg(n2w 104)Msg)as Addr.
rewrite evaluate_eqn in E;cbn[Yly prologue Yh guestFn_frame_prologue body evaluate_body]in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w))as[Dom|Out].
2:{ pose proof(YazL s _ _ Addr Out)as Bad;unfold QU.increment in Bad;rewrite Bad in E;injection E as _<-;reflexivity. }
pose proof(YOd s _ _ _ Addr Dom Ca)as Read;unfold QU.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st)in E;change b with Ycba in E;rewrite(evaluate_eqn(Seq a Ycba))in E end.
cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
change(FLOOKUP(locals entry)(strlit "ca"))with(Some(ValWord addr))in E.
assert(Guard:bool_decide(addr=n2w 0)=false)by(destruct(bool_decide(addr=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn[word_cmp ValWord]in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with YcbX in E end.
destruct(evaluate(YcbX,entry))as[o u]eqn:P in E.
assert(Bind:Ya entry(strlit "msg")msg)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
pose proof(Ycbi entry u addr msg o M eq_refl Bind Flag P)as Keep.
destruct o;[injection E as _<-;exact Keep|].
destruct(evaluate(Ycba,u))as[q v]eqn:Q in E;injection E as _<-;rewrite ?Q.
exact(eq_trans(Ycbb u v q(eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M))Q)Keep).
Qed.
End Q8s.
Module QaRb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU.
Open Scope N_scope.
Import Qa0c Qa0b Qa2d QkO.
Local Opaque evaluate Yi.
Import QaRY Q8s Qa2e Qab Qa2d Qa0c.
Theorem Ycbk {F}(s:state 64 F)addr bs:code s=Yi ->N.of_nat(List.length bs)<=18 ->length_bytes s addr(n2w 0)bs ->YaUY bs=n2w 0 ->YUm s addr.
Proof.
intros C W Bytes Zero entry last rv Eq A Run.
assert(Ce:code entry=Yi)by(change(code(Yj entry)=Yi);rewrite Eq;exact C).
destruct(YTx _ _ _ _ _ _ _ _(or_intror(ex_intro _ rv eq_refl))Run)as(args&pc&ls&sh&ret&u&fin&Args&Lookup&Call&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Ce,YaUd in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(b:=st)in Call end.
assert(B:length_bytes b addr(n2w 0)bs).
{ apply(YaB3 s b);[exact(f_equal(@memory _ _)Eq)|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|exact Bytes]. }
assert(P:Ya b(strlit "p")addr/\Ya b(strlit "n")(n2w 18)).
{ split;unfold b,Ya;change(locals(set_locals _ _))with(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "n",ValWord(n2w 18)));rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(YcbV b u addr(n2w 18)bs ret(proj1 P)(proj2 P)W B Zero Call)as V;subst ret.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;cbn in Tail.
rewrite evaluate_eqn in Tail;injection Tail as<- _;reflexivity.
Qed.
End QaRb.
Module QaRc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Open Scope N_scope.
Definition Ycbl(hi:word 64):list(word 64):=List.map(fun shift=>n2w((N.shiftr(w2n hi)shift)mod 256))[24;16;8;0].
End QaRc.
Module QaRd.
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
Import Qbe QvV QT QU Qaa QaA Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhm QVU Qep QlV Qab.
Definition Ycbm {F}(s t:state 64 F) (dst value:word 64):=forall a,Yio t a=if decide(a=dst)then Some(w2w value)else Yio s a.
Lemma Ycbn {F}(s t:state 64 F)p v off rhs value tail ret:Ya s(strlit "p")p ->Ya s(strlit "v")v ->eval s rhs=Some(ValWord value) ->evaluate(Seq(StoreByte(Yaew(strlit "p")off)rhs)tail,s)=(Some(panSem.Return ret),t) ->exists u,Ya u(strlit "p")p/\Ya u(strlit "v")v/\Ycbm s u(p+n2w off)%w value/\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros P V Val E;destruct(YdO _ _ _ _ _(fun a b v R=>Y40(StoreByte(Yaew(strlit "p")off)rhs)eq_refl a b _ R)E)as(u&W&End).
pose proof(Yb9Z _ _ _ _ W)as L.
destruct(Ybp3 s u _ _ _ value(Yaex s _ off p P)Val W)as[At Other].
exists u;split;[unfold Ya;rewrite L;exact P|split;[unfold Ya;rewrite L;exact V|split;[|exact End]]].
intros a;destruct(decide _)as[->|D];auto.
Qed.
Theorem Ycbo {F}(s t:state 64 F)p v ret:Ya s(strlit "p")p ->Ya s(strlit "v")v ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->forall a,Yio t a=if decide(a=(p+n2w 3)%w)then Some(w2w v)else if decide(a=(p+n2w 2)%w)then Some(w2w(word_lsr v 8))else if decide(a=(p+n2w 1)%w)then Some(w2w(word_lsr v 16))else if decide(a=(p+n2w 0)%w)then Some(w2w(word_lsr v 24))else Yio s a.
Proof.
intros P0 V0 Run;set(s0:=s)in*.
destruct(Ycbn s0 t p v 0(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 24))) (word_lsr v 24)_ ret P0 V0 ltac:(cbn[eval];rewrite V0;reflexivity)Run)as(s1&P1&V1&B1&Tail1).
destruct(Ycbn s1 t p v 1(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 16))) (word_lsr v 16)_ ret P1 V1 ltac:(cbn[eval];rewrite V1;reflexivity)Tail1)as(s2&P2&V2&B2&Tail2).
destruct(Ycbn s2 t p v 2(panLang.Shift ast.Lsr(Var Local(strlit "v")) (Const(n2w 8))) (word_lsr v 8)_ ret P2 V2 ltac:(cbn[eval];rewrite V2;reflexivity)Tail2)as(s3&P3&V3&B3&Tail3).
destruct(Ycbn s3 t p v 3(Var Local(strlit "v"))v _ ret P3 V3 V3 Tail3)as(s4&P4&V4&B4&Tail4).
rewrite evaluate_eqn in Tail4;cbn[evaluate_body eval]in Tail4;injection Tail4 as _<-;intro a.
change(Yio(empty_locals s4)a)with(Yio s4 a).
rewrite B4,B3,B2,B1;reflexivity.
Qed.
Import QaRc Qa0c Qa0b.
Lemma Ycbp(v:word 64)n:n2w((N.shiftr(w2n v)n)mod 256)=w2w(w2w(word_lsr v n):word 8):>word 64.
Proof. unfold w2w;rewrite w2n_n2w,w2n_lsr,N.shiftr_div_pow2;reflexivity. Qed.
Theorem Ycbq {F}(s t:state 64 F)p v ret:w2n p+4<=dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->length_bytes t p(n2w 0)(Ycbl v).
Proof.
intros Fit P V Run;pose proof(Ycbo s t p v ret P V Run)as Bytes.
cbn[Ycbl List.map length_bytes YaB2].
repeat rewrite word_add_n2w.
assert(D:forall i j,i<4 ->j<4 ->i<>j ->(p+n2w i)%w<>(p+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
repeat split.
- exists(w2w(word_lsr v 24):word 8);split.
+change(Yio t(p+n2w 0)%w=Some(w2w(word_lsr v 24)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycbp.
- exists(w2w(word_lsr v 16):word 8);split.
+change(Yio t(p+n2w 1)%w=Some(w2w(word_lsr v 16)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycbp.
- exists(w2w(word_lsr v 8):word 8);split.
+change(Yio t(p+n2w 2)%w=Some(w2w(word_lsr v 8)));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+apply Ycbp.
- exists(w2w v:word 8);split.
+change(Yio t(p+n2w 3)%w=Some(w2w v));rewrite Bytes.
repeat match goal with|-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+unfold w2w;rewrite w2n_n2w;reflexivity.
Qed.
End QaRd.
Module QaRe.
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
Import Qbe QT QU Qaa Qap QN QdS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaRd Qhm QlV.
Lemma Ycbr {F} f body(s t:state 64 F)dst rhs tail ret p v:FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->code s=Yi ->eval s dst=Some(ValWord p) ->eval s rhs=Some(ValWord v) ->evaluate(Seq(Call(Some(None,None))f[dst;rhs])tail,s)=(Some(panSem.Return ret),t) ->exists en z rv,code en=Yi/\Ya en(strlit "p")p/\ Ya en(strlit "v")v/\ (forall a,Yio en a=Yio s a) /\evaluate(body,en)=(Some(panSem.Return rv),z) /\ evaluate(tail,set_locals(locals s)z)=(Some(panSem.Return ret),t).
Proof.
intros Fn C D V E;destruct(YrT _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&Args&L&Call&End).
cbn[extra.OPT_MMAP]in Args;rewrite D,V in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,z,rv end;repeat split;auto.
Qed.
Lemma Ycbs {F}(s t:state 64 F)p v rv:Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p+4<=dimword 64 ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->forall a,w2n a<w2n p ->Yio t a=Yio s a.
Proof.
intros P V Fit Run a Earlier;rewrite(Ycbo s t p v rv P V Run a).
repeat match goal with|- context[decide ?prop]=>let H:=fresh "Same" in destruct(decide prop)as[H|H];[subst a;rewrite Yq in Earlier by lia;lia|]end;reflexivity.
Qed.
Definition Ycbt:exp 64:=Cmp Equal(Op And[Var Local(strlit "p");Const(n2w 7)])(Const(n2w 0)).
Lemma Ycbu {F}(s:state 64 F)p:Ya s(strlit "p")p ->w2n p mod 8=4 ->eval s Ycbt=Some(ValWord(n2w 0)).
Proof.
intros P Off;cbn[Ycbt eval extra.OPT_MMAP];rewrite P.
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
change(Some(ValWord(if bool_decide(word_and p(n2w 7)=n2w 0)then(n2w 1:word 64)else n2w 0))=Some(ValWord(n2w 0))).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones.
change(w2n p mod 2^3)with(w2n p mod 8);rewrite Off;reflexivity.
Qed.
Theorem Ycbv {F}(s t:state 64 F)p v ret:code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "v")v ->w2n p mod 8=4 ->w2n p+8<=dimword 64 ->evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->forall a,w2n a<w2n p ->Yio t a=Yio s a.
Proof.
intros C P V Off Fit Run a Early;cbv[Yh guestFn_st_be64 body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>change g with Ycbt in Run end.
rewrite(Ycbu s p P Off)in Run;cbn iota in Run;rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
destruct(Ycbr _ _ s t(Var Local(strlit "p")) (panLang.Shift ast.Lsr(Var Local(strlit "v"))(Const(n2w 32)))_ ret p(word_lsr v 32)Yaf4 C P ltac:(cbn[eval];rewrite V;reflexivity)ltac:(exact Run))as(en&z&rv&Ce&Pe&Ve&Data&B&Tail).
set(u:=set_locals(locals s)z)in Tail.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)Ce).
destruct(Ycbr _ _ u t _(Var Local(strlit "v"))_ ret(p+n2w 4)%w v Yaf4 Cu(Yaex u _ 4 p P)V Tail)as(en2&last&rv2&_&P2&V2&Data2&B2&End).
rewrite evaluate_eqn in End;injection End as _<-.
change(Yio last a=Yio s a).
assert(A:w2n(p+n2w 4)%w=w2n p+4)by(rewrite Yq by lia;reflexivity).
rewrite(Ycbs _ _ _ _ _ P2 V2 ltac:(lia)B2 a ltac:(lia)),Data2.
change(Yio z a=Yio s a);rewrite(Ycbs _ _ p(word_lsr v 32)rv Pe Ve ltac:(lia)B a Early);apply Data.
Qed.
End QaRe.
Module QaRf.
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
Import Qbe QT QU Qaa Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaRe QaRd Qhm QlV QaRc Qa0c Qa0b.
Lemma Ycbw {F}(s t:state 64 F)p hi: (forall i,i<4 ->Yio t(p+n2w i)%w=Yio s(p+n2w i)%w) ->length_bytes s p(n2w 0)(Ycbl hi) ->length_bytes t p(n2w 0)(Ycbl hi).
Proof.
intros Keep.
assert(One:forall i b,i<4 ->prefix_byte s(p+n2w i)%w b ->prefix_byte t(p+n2w i)%w b).
{ intros i b Small(w&R& ->);exists w;split;[change(Yio t(p+n2w i)%w=Some w);rewrite Keep by exact Small;exact R|reflexivity]. }
cbn[Ycbl List.map length_bytes YaB2];repeat rewrite word_add_n2w.
intros(B0&B1&B2&B3&_);repeat split.
- exact(One 0 _ ltac:(lia)B0).
- exact(One 1 _ ltac:(lia)B1).
- exact(One 2 _ ltac:(lia)B2).
- exact(One 3 _ ltac:(lia)B3).
Qed.
Theorem Ycbx {F}(s t:state 64 F)p hi mid lo ret:code s=Yi ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->Ya s(strlit "out")p ->Ya s(strlit "hi4")hi ->Ya s(strlit "mid8")mid ->Ya s(strlit "lo8")lo ->evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->length_bytes t p(n2w 0)(Ycbl hi).
Proof.
intros C Align Fit P H M L Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(Ycbr _ _ s t(Var Local(strlit "out"))(Var Local(strlit "hi4"))_ ret p hi Yaf4 C P H Run)as(e1&z1&r1&C1&P1&V1&_&R1&T1).
set(u1:=set_locals(locals s)z1)in T1.
assert(Cu1:code u1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R1)C1).
destruct(Ycbr _ _ u1 t _(Var Local(strlit "mid8"))_ ret(p+n2w 4)%w mid Fn Cu1(Yaex u1 _ 4 p P)M T1)as(e2&z2&r2&C2&P2&V2&D2&R2&T2).
set(u2:=set_locals(locals u1)z2)in T2.
assert(Cu2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R2)C2).
destruct(Ycbr _ _ u2 t _(Var Local(strlit "lo8"))_ ret(p+n2w 12)%w lo Fn Cu2(Yaex u2 _ 12 p P)L T2)as(e3&z3&r3&C3&P3&V3&D3&R3&T3).
rewrite evaluate_eqn in T3;injection T3 as _<-.
apply(Ycbw z1);[|exact(Ycbq e1 z1 p hi r1 ltac:(clear -Fit;lia)P1 V1 R1)].
intros i Small;change(Yio z3(p+n2w i)%w=Yio z1(p+n2w i)%w).
assert(A:forall j,j<=12 ->w2n(p+n2w j)%w=w2n p+j)by(intros j J;apply Yq;clear -Fit J;lia).
rewrite(Ycbv e3 z3 _ lo r3 C3 P3 V3 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R3(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D3.
change(Yio z2(p+n2w i)%w=Yio z1(p+n2w i)%w).
rewrite(Ycbv e2 z2 _ mid r2 C2 P2 V2 ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)ltac:(rewrite A by(clear;lia);clear -Align Fit;lia)R2(p+n2w i)%w ltac:(rewrite !A by(clear -Small;lia);clear -Small;lia)),D2;reflexivity.
Qed.
End QaRf.
Module QaRg.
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
Import Qbe QT QaA Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaRc Qa0c Qa0b QaRf.
Definition Ycby key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma Ycbz {F}(s:state 64 F)f ps body rt(vs:list(panSem.v 64))pc ls sh:FLOOKUP(code s)f=Some(ps,(body,rt)) ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->pc=body/\ls=FEMPTY|++list.ZIP(list.MAP fst ps,vs).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-;auto|discriminate].
Qed.
Theorem Ycc0 {F} (s t:state 64 F)key p hi mid lo:code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->evaluate(Ycby key hi mid lo,s)=(None,t) ->length_bytes t p(n2w 0)(Ycbl hi).
Proof.
intros C Ptr Align Fit Write;unfold Ycby in Write.
destruct(YbP _ _ _ _ _ Write Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ycbz s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Ycbx en z p hi mid lo val C Align Fit eq_refl eq_refl eq_refl eq_refl Call)end.
Qed.
End QaRg.
Module QaRh.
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
Import Qbe QT QU Qaa QaA Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhm QaRg.
Lemma Ycc1 {F}(s t:state 64 F)p ret:code s=Yi ->Ya s(strlit "out")p ->w2n p+20<=dimword 64 ->evaluate(Yh guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->YRd s t(w2n p)20.
Proof.
intros C P Fit Run.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(Yaf2 _ _ s t(Var Local(strlit "out"))_ _ ret p(w2n p)20 Yaf4 C P(fun u z rv _ Pu B=>st_be32_writes u z p rv(w2n p)20 Pu ltac:(lia)ltac:(lia)ltac:(lia)B)Run)as(u&Lu&Cu&Wu&Tail).
assert(Pu:Ya u(strlit "out")p)by(unfold Ya;rewrite Lu;exact P).
assert(A4:w2n(p+n2w 4)%w=w2n p+4)by(apply Yq;lia).
destruct(Yaf2 _ _ u t _ _ _ ret(p+n2w 4)%w(w2n p)20 Fn Cu(Yaex u _ 4 p Pu) (fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)Tail)as(v&Lv&Cv&Wv&More).
assert(Pv:Ya v(strlit "out")p)by(unfold Ya;rewrite Lv,Lu;exact P).
assert(A12:w2n(p+n2w 12)%w=w2n p+12)by(apply Yq;lia).
destruct(Yaf2 _ _ v t _ _ _ ret(p+n2w 12)%w(w2n p)20 Fn Cv(Yaex v _ 12 p Pv) (fun b z rv Code Pb B=>st_be64_writes b z _ rv(w2n p)20 Code Pb ltac:(lia)ltac:(lia)ltac:(lia)B)More)as(last&_&_&Wlast&End).
exact(Yaf3 _ _ _ _ _ Wu(Yaf3 _ _ _ _ _ Wv(Yaf3 _ _ _ _ _ Wlast(Yaez _ _ _ _ _ _ End)))).
Qed.
Theorem Ycc2 {F}(s t:state 64 F)key p hi mid lo:code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+20<=dimword 64 ->evaluate(Ycby key hi mid lo,s)=(None,t) ->YRd s t(w2n p)20.
Proof.
intros C Ptr Fit W;unfold Ycby in W.
destruct(YbP _ _ _ _ _ W Logic.I)as(vs&b&ls&sh&val&z&Args&L&Call&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as<-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(Yh guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ycbz s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Ycc1 en z p val C eq_refl Fit Call)end.
Qed.
End QaRh.
Module QaRi.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU QN Qad Qax QaM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcB QuS QaRg.
Lemma Ycc3 {F}(s t:state 64 F)key size:code s=Yi ->evaluate(Ymm key size,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;unfold Ymm in E;rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP eval option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Bytes:Ya entry(strlit "n")(n2w size))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
exact Mem.
Qed.
Definition Ycc4 key off(v:word 64):prog 64:=Call(Some(None,None))(strlit "st_be64")[Op asm.Add[Var Global key;Const(n2w off)];Const v].
Inductive signature_initialization(key:mlstring):prog 64->Prop:= |signature_done:signature_initialization key(panLang.Return(Const(n2w 0))) |signature_store off value tail:off<=24 ->signature_initialization key tail ->signature_initialization key(Seq(Ycc4 key off value)tail).
Inductive address_initializations:prog 64->Prop:= |final_signature key tail:key<>strlit "heap_ptr" ->signature_initialization key tail ->address_initializations(Seq(Ymm key 32)tail) |next_address key hi mid lo tail:key<>strlit "heap_ptr" ->address_initializations tail ->address_initializations(Seq(Ymm key 24)(Seq(Ycby key hi mid lo)tail)).
Definition after_address key:prog 64:=match YcS4 key with Seq _ tail=>tail|_=>Skip end.
Lemma Ycc5 key:List.In key YvF ->address_initializations(after_address key).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat first[apply next_address;[discriminate|]|apply final_signature;[discriminate|]|apply signature_store;[apply N.leb_le;reflexivity|]|apply signature_done].
Qed.
End QaRi.
Module QaRj.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QN Qad QaM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcB Qae QaRg Qhm QaRh QaRi Qam Qaa.
Lemma Ycc6 {F} key p plan:signature_initialization key plan ->forall(s t:state 64 F)ret,code s=Yi ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+32<=dimword 64 ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->YRd s t(w2n p)32.
Proof.
intros Shape;induction Shape as[|off value tail Small Steps IH];intros s t ret C Ptr Fit Run.
- exact(Yaez s t _ ret _ _ Run).
- assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
assert(Off:w2n(p+n2w off)%w=w2n p+off)by(apply Yq;lia).
destruct(Yaf2 _ _ s t _ _ _ ret(p+n2w off)%w(w2n p)32 Fn C(YdQ s key p off Ptr) (fun en last rv Ce D E=>st_be64_writes en last _ rv(w2n p)32 Ce D ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u&_&Cu&B&E).
apply(Yaf3 _ _ _ _ _ B);apply(IH u t ret Cu);[rewrite(proj1 B);exact Ptr|exact Fit|exact E].
Qed.
Theorem Ycc7 {F}plan:address_initializations plan ->forall(s t:state 64 F)ret cursor cell,code s=Yi ->Yn s cursor ->w2n cursor<=w2n Yy ->w2n cell+8<=w2n cursor ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros Shape;induction Shape as[key tail Ne Signature|key hi mid lo tail Ne Steps IH];intros s t ret hp cell C Heap Limit Earlier Run.
- destruct(YaG(Ymm key 32)_ _ _ _ eq_refl Run)as(u&Alloc&End).
destruct(Ytu s u key 32 hp C Heap Limit eq_refl Alloc)as(Room&_&_&G).
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(Ycc6 key hp tail Signature u t ret(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)Ptr ltac:(pose proof(w2n_lt(Yac hp(n2w 32)));lia)End)as B.
rewrite(proj2 B cell(or_introl Earlier)),(Ycc3 _ _ _ _ C Alloc);reflexivity.
- destruct(YaG(Ymm key 24)_ _ _ _ eq_refl Run)as(u&Alloc&T).
destruct(YaG(Ycby key hi mid lo)_ _ _ _ eq_refl T)as(z&Fill&End).
destruct(Ytu s u key 24 hp C Heap Limit eq_refl Alloc)as(Room&Upper&_&G).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)as Cu.
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(Ycc2 u z key hp hi mid lo Cu Ptr ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Fill)as B.
assert(Next:Yn z(Yac hp(n2w 24))).
{ unfold Yn;rewrite(proj1 B),G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence. }
rewrite(IH z t ret _ cell(eq_trans(evaluate_code_invariant _ _ _ _ Fill)Cu)Next Upper ltac:(lia)End), (proj2 B cell(or_introl Earlier)),(Ycc3 _ _ _ _ C Alloc);reflexivity.
Qed.
End QaRj.
Module QaRk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qad Qaj Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QfX QaB Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import ProtectedGlobal.
Import Qac QaNc QaCj QxW Qdc QcB Qlc QfX QaRg Qab QuS QaRc Qa2d Qa0c.
Definition Ycc8 key(hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma Ycc9 key:List.In key YvF ->exists hi mid lo tail,YcS4 key=Seq(Ycc8 key hi mid lo)tail/\YaUY(Ycbl hi)=n2w 0.
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat eexists;reflexivity. Qed.
Theorem YccA {F}(start s t:state 64 F)key ret:List.In key YvF ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCD s ->evaluate(YCD,s)=(Some(panSem.Return ret),t) ->exists p hi mid lo tail before after final,YcS4 key=Seq(Ycc8 key hi mid lo)tail/\YaUY(Ycbl hi)=n2w 0/\ reached QG.entry_call start(YcS4 key)before/\FLOOKUP(globals before)key=Some(ValWord p) /\ evaluate(Ycc8 key hi mid lo,before)=(None,after) /\ reached QG.entry_call start tail after/\evaluate(tail,after)=(Some(panSem.Return ret),final) /\Yx t=Yx final/\(exists cursor,Yn before cursor/\ w2n p+24<=w2n cursor<=w2n Yy/\aligned 3 p) /\length_bytes after p(n2w 0)(Ycbl hi).
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check.
unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed&Init) &Stable) &K) &Effects) &Other) &Mark).
pose proof(YcS5 key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(YcS2 _ _ _ Site _ _ _ _ _ At Run)as(u&last&Path&Reach&Body).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(fin&End&Frame);rewrite Run in End;injection End as<-.
pose proof(YCP(YcS3 key)Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp&H&Low&Hi&Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(YaG(Ymm key 24)_ _ _ _ eq_refl Body)as(v&Alloc&Tail).
destruct(Ytu u v key 24 hp(proj1 Mu)H Hi eq_refl Alloc)as(Room&Limit&_&G).
pose proof(YI _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(Ycc9 key Member)as(hi&mid&lo&tail&Shape&Z).
assert(Before:reached QG.entry_call start(YcS4 key)v)by(eapply reached_child;[exact Reach|apply seq_right_run;exact Alloc]).
pose proof Before as Before';rewrite Shape in Tail,Before'.
destruct(YaG(Ycc8 key hi mid lo)tail v last _ eq_refl Tail)as(after&Write&Remaining).
exists hp,hi,mid,lo,tail,v,after,last;split;[exact Shape|split;[exact Z|split;[exact Before|split;[exact Ptr|split;[exact Write|split]]]]].
- eapply reached_child;[exact Before'|apply seq_right_run;exact Write].
- split;[exact Remaining|split;[exact Frame|]].
split.
+exists(Yac hp(n2w 24));split;[|split;[lia|exact Al]].
unfold Yn;rewrite G,!FLOOKUP_UPDATE;repeat match goal with|-context[decide ?D]=>destruct(decide D)end;congruence.
+apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
exact(Ycc0 v after key hp hi mid lo(proj1 Mv)Ptr Al ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Write).
Qed.
End QaRk.
Module QaRl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QiB QaM QaX Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qbb Qpy QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import ProtectedGlobal.
Import QaCj Qdc Qlc Qab QuS QaRc QaRf Q8s QaRb Qa2d Qa0c QaRh QaRi QaRj QaRk QlV QUd Qae.
Import byte alignment.
Theorem YccB {F}(start s t:state 64 F)key ret:List.In key YvF ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YCD s ->evaluate(YCD,s)=(Some(panSem.Return ret),t) ->exists p hi,FLOOKUP(globals t)key=Some(ValWord p) /\aligned 3 p/\w2n p+4<=dimword 64/\length_bytes t p(n2w 0)(Ycbl hi) /\YaUY(Ycbl hi)=n2w 0.
Proof.
intros K M Base Enter Run;destruct(YccA start s t key ret K M Base Enter Run)as(p&hi&mid&lo&tail&before&after&fin&Shape&Nonzero&Before&Ptr&Fill&At&End&Frame& (hp&H& (Floor&Limit) &Align) &Bytes).
pose proof(YN _ _(proj1 M)_ _ Before)as C.
pose proof(Ycc2 before after key p hi mid lo C Ptr ltac:(pose proof(w2n_lt hp);lia)Fill)as Write.
assert(Cursor:Yn after hp)by(unfold Yn;rewrite(proj1 Write);exact H).
pose proof(Ycc5 key K)as ShapeTail;unfold after_address in ShapeTail;rewrite Shape in ShapeTail;cbn iota in ShapeTail.
assert(Eval:evaluate(YcS4 key,before)=(Some(panSem.Return ret),fin)).
{ rewrite Shape,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Fill;exact End. }
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &Stable) &_) &_) &_).
exists p,hi;split.
- rewrite(f_equal snd Frame:globals t=globals fin),(Yao _ _ Closed(_,before)C Stable _ _ Eval);exact Ptr.
- split;[exact Align|split;[pose proof(w2n_lt hp);lia|]].
split;[|exact Nonzero];apply(Ycbw after t p hi);[|exact Bytes].
intros i I;set(a:=(p+n2w i)%w).
assert(Low:w2n(byte_align a)+8<=w2n hp).
{ unfold byte_align;rewrite w2n_align;change(w2n a/8*8+8<=w2n hp);unfold a;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Ycc7 tail ShapeTail after fin ret hp(byte_align a) (YN _ _(proj1 M)_ _ At)Cursor Limit Low End)as Kept.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(Dom:memaddrs t=memaddrs after)by(rewrite Dt,(YbH _ _ _ _ Enter),(YbH _ _ _ _ At);reflexivity).
assert(Be:be t=be after)by(rewrite Bt,(QUd.reached_byte_order _ _ _ _ Enter),(QUd.reached_byte_order _ _ _ _ At);reflexivity).
unfold Yio,mem_load_byte;rewrite Dom,Be,(f_equal fst Frame:memory t=memory fin),Kept;reflexivity.
Qed.
Theorem YccC {F}(s t:state 64 F)p hi:aligned 3 p ->w2n p+4<=dimword 64 ->code t=Yi ->memaddrs t=memaddrs s ->be t=be s ->memory t p=memory s p ->length_bytes s p(n2w 0)(Ycbl hi) ->YaUY(Ycbl hi)=n2w 0 ->YUm t p.
Proof.
intros Align Fit C Dom Endian Keep Bytes Flag;apply(Ycbk t p(Ycbl hi)C ltac:(change(4<=18);lia));[|exact Flag].
apply(Ycbw s t p hi);[|exact Bytes];intros i Small.
assert(A:byte_align(p+n2w i)%w=p).
{ apply word_eq_w2n;unfold byte_align;rewrite w2n_align;change(w2n(p+n2w i)%w/8*8=w2n p).
rewrite Yq by lia;apply aligned_w2n in Align;change(w2n p mod 8=0)in Align;lia. }
unfold Yio,mem_load_byte;rewrite Dom,Endian,A,Keep;reflexivity.
Qed.
End QaRl.
Module QaRm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbs Qva QJ Qaf QT QN QY QaCj QvK QaCk Qav QG Qak Qbj Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal QtT QgW.
Local Abbreviation sys:=(Yh guestFn_process_unchecked_system_transaction).
Definition YccD {F}(start last:state 64 F):Prop:=exists before,evaluate(fst(split_sequence 13 YpZ),set_locals FEMPTY(dec_clock start))=(None,before) /\ evaluate(Y91,before)=(None,last).
Lemma YccE {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YCD u/\evaluate(YCD,u)=(Some(panSem.Return ret),v) /\ Yj last=Yj v/\reached YEb last sys s/\code last=Yi/\ YccD start last.
Proof.
intros C Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybdp _ _ 13 YpZ main sys s Closed C Spine Mark More)as(x&Prefix&To).
pose proof(YcSM 13 YpZ main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y91 YEb)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya3 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _ Closed Y91 _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y91,x)=(None,_) |- _=>destruct(Ydh x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YCD,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact Frame|split;[exact Rest|split]]].
*exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge)).
*exists x;split;[exact Prefix|assumption].
Qed.
Lemma YccF {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YCD u/\evaluate(YCD,u)=(Some(panSem.Return ret),v) /\ Yj last=Yj v/\reached YEb last sys s/\code last=Yi.
Proof.
intros Code At.
destruct(YccE start s Code At)as(u&v&ret&last&Visit&Run&Frame&Path&C&_).
exists u,v,ret,last;exact(conj Visit(conj Run(conj Frame(conj Path C)))).
Qed.
End QaRm.
Module QXy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qkf Qdy.
Definition system_fields:=match YbSx with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YPe system_fields.
Import QaI QtN QaNb QbN Qzr Qai Qac Qbw.
Theorem YccG {F}(start last:state 64 F)msg ptr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yh5 last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->Yl last msg 104=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(YeX _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdD _ _ _ _ _ Steps)as Reach.
pose proof(Yas _ _ _ _ Reach)as Order.
pose proof(YNg start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(YnB _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbT9),(proj2 YbT9)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YbSn st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:QaNb.target_fact ptr 104 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcRz ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exact(Cell eq_refl).
Qed.
End QXy.
Module QaRn.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ QQ QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY QaX.
Import Q95 Qdy.
Import QaHT Qs5 QXy QaO.
Fixpoint record_store_prefix(key:mlstring)(size:N)(steps:nat)(p:prog 64):option(prog 64):=match steps with|O=>Some p|S n=>match p with Seq(Store addr _)b=>match b,YAp key addr with|Store _ _,_=>None|_,Some off=>if off<? size then record_store_prefix key size n b else None|_,_=>None end|_=>None end end.
Lemma YccH {F} key size n p q:record_store_prefix key size n p=Some q ->forall(s last:state 64 F)base rest target,mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->follows_route(List.repeat seq_second n++rest)p s target last ->exists u,reached p s q u/\follows_route rest q u target last/\locals u=locals s/\globals u=globals s/\be u=be s/\ forall a,w2n a<w2n base ->memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p Check s last base rest target M K Fit Path.
- injection Check as<-;exists s;split;[apply reached_root|auto 8].
- destruct p;try discriminate Check;destruct p1;try discriminate Check.
lazymatch type of Check with context[YAp _ ?addr]=>idtac end||cbn[record_store_prefix]in Check.
lazymatch type of Check with context[YAp _ ?addr]=>destruct(YAp key addr)as[off|]eqn:Off end.
all:assert(Ne:forall a v,p2<>Store a v)by(destruct p2;intros;discriminate).
2:destruct p2;discriminate Check.
assert(Red: (if off<? size then record_store_prefix key size n p2 else None)=Some q)by(destruct p2;exact Check||discriminate).
destruct(off<? size)eqn:Sm in Red;[apply N.ltb_lt in Sm|discriminate].
destruct Path as(b&z& [= <-] &Edge&Tail);inversion Edge;subst;[exfalso;eapply Ne;reflexivity|].
lazymatch goal with E:evaluate(Store ?a ?e,s)=(None,z) |- _=>pose proof(Ybr _ _ _ _ E)as(L&G);pose proof(evaluate_invariants _ _ _ _ E)as(_&_&Byte&_);pose proof(record_store key size a e off Off Sm F s z None base)as Keep;destruct(IH _ Red z last base rest target(YI _ _ _ _ E M)ltac:(unfold Ya;rewrite L;exact K)Fit Tail)as(u&Here&End&Loc&Glob&Endian&Mem);exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Here]|];split;[exact End|split;[congruence|split;[congruence|split;[congruence|intros x Low;rewrite(Mem x Low);exact(proj1(Keep x M K Fit Low E))]]]]end.
Qed.
Example system_environment_store_check:record_store_prefix(strlit "te")200 5 YcSX=Some YbSx.
Proof. reflexivity. Qed.
Definition YccI:=match record_store_prefix(strlit "m")176 12 QXy.system_fields with Some q=>q|None=>Skip end.
Example system_message_store_check:record_store_prefix(strlit "m")176 12 QXy.system_fields=Some YccI.
Proof. reflexivity. Qed.
End QaRn.
Module QaRo.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QkI Qd7 QaX.
Import QaNg Qdy.
Definition YccJ:=List.tl YIB.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Example environment_route_to_output:unique_route(binding_tail::YccJ)YPe YcSd Yh5.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaRo.
Module QaRp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qcq QaT Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdW QiP QdQ Qlo QHF.
Lemma YccK {F}(s:state 64 F)out sp fp tab ks ns ord pos size stride cap:YdN s tab ks ns ord pos size stride cap ->w2n out+96<=w2n tab ->Ybkb out sp fp ks ns ord stride cap.
Proof.
intros((Lo&Ns&_) &Keys&Nodes&_)Before a Cell.
change(a=(out+n2w 80)%w \/a=(out+n2w 88)%w)in Cell.
destruct Cell as[->| ->];unfold Yxq;rewrite Yq by(pose proof(w2n_lt tab);lia);repeat split;left;lia.
Qed.
Lemma YccL {F}(s:state 64 F)out sp fp tab stop size stride:Yzs s tab stop size stride ->w2n out+96<=w2n tab ->Ybkx s out sp fp stop tab.
Proof.
intros(_&_&Bounds&ks&ns&ord&half&Lay&Head&Empty&Min&_)Before.
exists ks,ns,ord,(n2w 0),size,stride,(2*half),(n2w 1).
split;[lia|split;[lia|split;[right;lia|split]]].
- exact(YccK s out sp fp tab ks ns ord(n2w 0)size stride(2*half)Lay Before).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact Lay]]]].
Qed.
End QaRp.
Module QaRq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO Qkf Qdy QtN.
Import extra.
Import QaRp Qcq QdW Qab QbN.
Definition warm_tail:=let fix skip_stores(p:prog 64):prog 64:=match p with Seq(Store _ _)q=>skip_stores q|DecCall _ _ _ _ q=>q|_=>Skip end in skip_stores system_fields.
Definition YccM:=spine_route YPe warm_tail.
Definition YccN {F}(last:state 64 F)msg:=exists u tab stop,mapped u/\Ya u(strlit "aa")tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\Yzs u tab stop 20 24/\ Ybkx u(msg+n2w 48)%w(n2w 0)(n2w 0)stop tab/\follows_route YccM warm_tail u Yh5 last.
Definition YccO {F} ds p:=forall(s last:state 64 F)msg,mapped s ->Yqk s msg ->follows_route ds p s Yh5 last ->YccN last msg.
Lemma YccP {F} e v ds b:Store e v<>b ->@YccO F ds b -> @YccO F(seq_second::ds)(Seq(Store e v)b).
Proof.
intros Ne More s last msg M A(q&u& [= <-] &Edge&Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>exact(More _ _ msg(YI _ _ _ _ E M)(Y38 _ _ _(proj2(Ybr _ _ _ _ E))A)Tail)end.
Qed.
Lemma warm_binding {F}:@YccO F(binding_tail::YccM)(DecCall(strlit "aa")One(strlit "htab_new")(YI6 20 4)warm_tail).
Proof.
intros s last msg Map(tab&fp&sp&Ptr&Ord&End)(q&u& [= <-] &Edge&Rest).
pose proof(proj1 Ptr)as Hp;destruct Ord as(Low&Hi&_&_&_&Al&_).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),?fin) |- _=>destruct E as(vs&Args&Look&_);cbn[YI6 extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y6v ent fin tab 20 24 4 _ Map Hp Low Hi Al eq_refl eq_refl eq_refl B)as(-> &stop&New)end;lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,tab,stop;split;[exact(YI _ _ _ _ B Map)|];split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Low|];split;[exact End|split;[exact New|split;[apply YccL with(size:=20)(stride:=24);[exact New|rewrite Yq by(pose proof(w2n_lt tab);lia);lia]|exact Rest]]]]end end.
Qed.
Theorem YccQ {F}:@YccO F system_field_steps system_fields.
Proof. repeat(apply YccP;[discriminate|]);apply warm_binding. Qed.
Import Q5q Qah Qbw QaI QaNk Qaw Qzr Qai QaX Qac.
Import SourceSemantics.
Theorem YccR input ctxt s0 k last msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yh5 last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->YccN last msg.
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(YeX _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Steps))as Order.
pose proof(YNg start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
rewrite(proj1 YbT9),(proj2 YbT9)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YcTE st _ _(proj1 Map)Arena B)as(m& -> &Region&Zero)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in*end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Ya in M;rewrite(YnB _ _ _ _(strlit "m")entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu)Rest)in M.
unfold Ya in W;rewrite W in M;injection M as<-.
exact(YccQ entry last m Mu Region Rest).
Qed.
Import Qvz QaT QaL Qae.
Definition YccS:=match warm_tail with Seq _ q=>q|_=>Skip end.
Definition YccT:=spine_route YPe YccS.
Lemma YccU:warm_tail=Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))YccS/\YccM=seq_second::YccT.
Proof. split;reflexivity. Qed.
Example warm_publication_route:unique_route YccM YPe warm_tail Yh5.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YccV {F}(last:state 64 F)msg:YccN last msg ->Ya last(strlit "m")msg ->exists next tab stop,mapped next/\Ya next(strlit "m")msg/\Yan next msg 152 tab/\sourceBase<=w2n tab/\w2n msg+176<=w2n tab/\ Yzs next tab stop 20 24/\follows_route YccT YccS next Yh5 last.
Proof.
intros(u&tab&stop&M&Aa&Base&Low&Created&Layout&Route)Bound.
assert(Msg:Ya u(strlit "m")msg).
{ unfold Ya in*;rewrite<-(YnB _ _ _ _(strlit "m")u last warm_publication_route ltac:(vm_compute;reflexivity) (proj1 M)Route);exact Bound. }
rewrite(proj1 YccU),(proj2 YccU)in Route.
destruct Route as(q&next& [= <-] &Edge&Tail);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Store _ _,u)=(None,_) |- _=>rename E into W end.
destruct(Ybmi u next _(Var Local(strlit "aa"))_(panSem.Word tab) (Ybj u _ msg(n2w 152)Msg)Aa W)as(Access&Store&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ W))as Dom;destruct Created as(H&Al&Size&Empty).
exists next,tab,stop;split;[exact(YI _ _ _ _ W M)|split;[unfold Ya;rewrite(proj1(Ybr _ _ _ _ W));exact Msg|]]. split;[split;[rewrite Dom;exact Access|exact Store]|split;[exact Base|];split;[exact Low|split;[|exact Tail]]].
split;[unfold Yn;rewrite(proj2(Ybr _ _ _ _ W));exact H|split;[exact Al|split;[exact Size|]]].
apply(YQC u next stop stop tab _ _ _ Empty(N.le_refl _)Dom).
intros off Small;unfold Yl;apply Other;intro Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QaRq.
Module QTZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO Qdy.
Import extra.
Import Qcq Qab.
Import alignment.
Import QaRq Qvz QaT QaL Qae Qha.
Definition warm_final_fields:=match YccS with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route YPe warm_final_fields.
Lemma storage_constructor_shape:YccS=DecCall(strlit "ak")One(strlit "htab_new")(YI6 52 4)warm_final_fields/\YccT=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.
Definition YccW {F}(s:state 64 F)msg tab hp:=mapped s/\Ya s(strlit "m")msg/\Yan s msg 152 tab/\w2n msg+176<=w2n tab/\Yzs s tab hp 20 24.
Lemma YccX {F}(s t:state 64 F)msg tab old stop:YccW s msg tab old ->mapped t ->Ya t(strlit "m")msg ->Yn t stop ->aligned 3 stop ->w2n old<=w2n stop<=w2n Yy ->memaddrs t=memaddrs s -> (forall a,w2n a+8<=w2n old ->(a=(msg+n2w 152)%w \/w2n tab<=w2n a) ->memory t a=memory s a) ->YccW t msg tab stop.
Proof.
intros(_&_& (D&Field) &Low&_&_&Room&Empty)M Msg Heap Al Grow Dom Keep.
split;[exact M|split;[exact Msg|split;[split;[rewrite Dom;exact D|unfold Yl in*;rewrite Keep;[exact Field|rewrite Yq by(pose proof(w2n_lt old);lia);lia|auto]]|split;[exact Low|]]]].
split;[exact Heap|split;[exact Al|split;[lia|]]];apply(YQC s t old stop tab _ _ _ Empty ltac:(lia)Dom).
intros off O;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt old);lia);[lia|right;lia].
Qed.
Lemma YccY {F}(s last:state 64 F)msg tab hp:YccW s msg tab hp ->sourceBase<=w2n tab ->follows_route YccT YccS s Yh5 last ->exists u stop,YccW u msg tab stop/\Ya u(strlit "ak")hp/\w2n hp+88<=w2n stop/\follows_route warm_final_steps warm_final_fields u Yh5 last.
Proof.
intros Own Low Route;pose proof Own as(M&Msg&Field&Before&Heap&Al&Room&Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q&u& [= <-] &Edge&Rest).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>destruct E as(vs&Args&Look&_);cbn[YI6 extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y6v ent fin hp 52 56 4 _ M Heap ltac:(lia) (proj2 Room)Al eq_refl eq_refl eq_refl B)as(-> &stop&H&Align&Range&New);lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj(proj1 Range)Rest)]];apply(YccX s u msg tab hp stop Own(YI _ _ _ _ B M));[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact H|exact Align|lia|exact(proj1(evaluate_invariants _ _ _ _ B))|intros a Bound _;exact(YbkA ent fin hp _ a M Heap(proj2 Room)Bound B)]end end end.
Qed.
Definition YccZ:=Seq Skip Yh5.
Lemma Ycca:warm_final_fields=Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))YccZ/\warm_final_steps=[seq_second;seq_second].
Proof. split;reflexivity. Qed.
Lemma Yccb {F}(s last:state 64 F)msg tab hp ak:YccW s msg tab hp ->Ya s(strlit "ak")ak ->follows_route warm_final_steps warm_final_fields s Yh5 last ->YccW last msg tab hp/\Yan last msg 160 ak.
Proof.
intros Own Ak Route;pose proof Own as(M&Msg&_&Low&H&Al&Room&_).
rewrite(proj1 Ycca),(proj2 Ycca)in Route.
destruct Route as(q&u& [= <-] &E&q2&z& [= <-] &Sk&_& <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(Ybr _ _ _ _ W)as(L&G).
destruct(Ybmi s _ _(Var Local(strlit "ak"))_(panSem.Word ak)(Ybj s _ msg(n2w 160)Msg)Ak W)as(Access&Written&Same).
split;[|split;[rewrite(proj1(evaluate_invariants _ _ _ _ W));exact Access|exact Written]].
eapply(YccX s _ msg tab hp hp Own(YI _ _ _ _ W M));[unfold Ya;rewrite L;exact Msg|unfold Yn;rewrite G;exact H|exact Al|lia|exact(proj1(evaluate_invariants _ _ _ _ W))|].
intros a Bound Case;apply Same;intro Eq;subst a;destruct Case as[Eq|Above].
- apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yq in Above by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import SourceSemantics.
End QTZ.
Module QaRr.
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
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QQm.
Import alignment.
Definition Yccc(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "m")&&bool_decide(f=strlit "msg_new") |Seq panLang.Skip(DecCall k _ _ _ _)=>bool_decide(k=strlit "empty") |Seq(panLang.Call _ f(Var Local k::_))_=>bool_decide(k=strlit "aa")&&bool_decide(f=strlit "htab_set") |_=>false end.
Example ordinary_writers_exclusion:forallb(YaD Yccc writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example ordinary_init_exclusion:forallb(YaD Yccc Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yccd {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Yccc p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR Yccc Ykd ordinary_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel Yccc ordinary_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QaRr.
Module QaRs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qa5 QaX Qa2 Qax Qa7 Qad Qre Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qlg QeM Qae Qa9z Qre QdS Qad.
Local Opaque evaluate Yi.
Theorem Ycce {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists te,Yn s te/\ret=ValWord te/\Yn t(Yac te(n2w 176)) /\ (w2n te<=w2n Yy ->w2n te+176<=w2n(Yac te(n2w 176))).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 176)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yvs _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YOg in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,Y0m in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbSd st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac m(n2w 176))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac m(n2w 176))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qbg Qdy QbN QeT QcA QaRr QaCp QaGE Qac.
Theorem Yccf {F}(start s:state 64 F)msg tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaeL s ->Ya s(strlit "m")msg ->Yn s tab ->w2n msg+176<=w2n tab.
Proof.
intros M Base At Msg Ht.
destruct(YeX _ _ _ _ _ _ paid_region_route(proj1 M)At)as(en&Site&Steps).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct Steps as(q&bound& [= <-] &Edge&Path).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ paid_region_route(proj1 Me)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &B& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
destruct(Ycce(set_locals ls(dec_clock en))z val(proj1 Me)B)as(m&Ptr& -> &Next&Grow).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ B Me).
pose proof(YnB _ _ _ _(strlit "m")b s Ybej(proj2(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Lm.
unfold Ya in Msg;rewrite Lm in Msg;change(Ya b(strlit "m")msg)in Msg.
assert(Mm:Ya b(strlit "m")m)by apply YaS;unfold Ya in Msg,Mm;rewrite Mm in Msg;injection Msg as<-.
destruct(Yccd start en Y2C M Base eq_refl Site)as(h&H&Lo&Fit&Al).
change(Yn en m)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as ->.
specialize(Grow Fit).
pose proof(YtS _ _ Ybeg _ _ b s Ybej(proj1(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Prefix.
destruct(YfS _ _ _ _ _ Prefix)as(last&Run&Eq);change(evaluate(Ybei,b)=(None,last))in Run.
assert(Gb:globals last=globals b).
{ apply(proj1(proj2(Ybwm _ installed_message_fields b last m Mb(YaS _ _ _)ltac:(pose proof(w2n_lt(Yac m(n2w 176)));lia)Run))). }
pose proof(f_equal snd Eq)as Gl;change(globals last=globals s)in Gl;unfold Yn in Ht;rewrite<-Gl,Gb in Ht;change(Yn z tab)in Ht;unfold Yn in Ht,Next;rewrite Next in Ht;injection Ht as<-;exact Grow.
Qed.
End QaRs.
Module QaRt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ Qad Qae QaT Qab Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import QXy QaRo.
Lemma Yccg {F}(s t:state 64 F)te ret:code s=Yi ->Yn s te ->w2n te<=scratchStart ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->w2n te+176<=w2n(Yac te(n2w 176))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 176)val C eq_refl B)as(p&Old&Space&Lim&_)end.
change(Yn s p)in Old;unfold Yn in Old,Hp;rewrite Hp in Old;injection Old as<-.
exact(conj(Space Hi)Lim).
Qed.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Definition Ycch:=List.skipn 12 QXy.system_field_steps.
End QaRt.
Module Qy0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import Qha Qag QbB QaH.
Definition YBV f:=negb(existsb(fun n=>bool_decide(f=strlit n))["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";"verify_stateless_new_payload"]).
Example message_transaction_pointer:forallb(Qag.entry_ok(strlit "ts")YBV)(functions guestAst)=true/\ keeps_key(strlit "ts")YBV Ybk=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma reached_byte_order {F} root(start:state 64 F)p s:reached root start p s ->be s=be start.
Proof.
intros R;induction R;[reflexivity|rewrite<-IHR;destruct H;try reflexivity].
all:match goal with E:evaluate(_,?s)=(_,?t) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End Qy0.
Module QaRu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QaN QgM.
Import QaX QAT QbX QAr QRE QcN QgV.
Import QaMR QaPm QaPn QaRP QaRS QaRQ QaMZ QaLk Qy0 Qbb QaPl Qa6I.
Theorem Ycci {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->YcbB start h hdr ->reached QG.entry_call start Yb1S s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->YeC s h hp live kinds key len ->Ya s(strlit "node")node ->Yk0 s key len level ptr size ->Ya s(strlit "go")(n2w 0) ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(Yb1S,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YIK s t h hp live kinds r tag/\YcO t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfX live child/\memory t=memory s/\globals t=globals s).
Proof.
intros M B Suffix At Pool In Kind Buf N(K&Len&Lv&P&V)Off Bound Low T E.
destruct(YcKE start s t node key level len M At N K Lv Len Bound E)as(en&fin&seg&sl&pl&Site&Run&_&Mem&Gl&RetMem&RetGl&Keep&Exit&Se&Sl&Pl&Seg&Size&A&Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(YbH _ _ _ _ Site),(YbH _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qy0.reached_byte_order _ _ _ _ Site),(Qy0.reached_byte_order _ _ _ _ At);reflexivity).
destruct(YSo s en h hp live kinds Mem Gl D BE)as(Pen&Ben).
assert(Te:YcO en hdr)by(apply(YqT s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:Ya en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt&_&Bt&_);pose proof(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct(YcbA en fin h hp live kinds hdr node(YN _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_&_&_&R&On&Ns&Nc&Valid&_&M1&G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(YcbE start en fin h hp live kinds hdr node key len level seg sl pl ptr size M B Suffix Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne(Keep(strlit "key")_ ltac:(repeat split;discriminate)K)(Keep(strlit "level")_ ltac:(repeat split;discriminate)Lv)(Keep(strlit "klen")_ ltac:(repeat split;discriminate)Len) (Keep(strlit "vptr")_ ltac:(repeat split;discriminate)P)(Keep(strlit "vlen")_ ltac:(repeat split;discriminate)V)Se Sl Pl ltac:(rewrite Mem;exact Seg)ltac:(rewrite Mem;exact Size)Bound Short Blen Run)as(r&tag&R& (nh&more&ks&Pf&Hit&Kr&Grow&Buff) &Tf).
destruct(YSo fin t h nh more ks RetMem RetGl D2 B2)as(Pt&Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold Ya;rewrite(Ybg(strlit "go")YcKB eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split]].
+exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]].
+apply(YqT fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End QaRu.
Module QaRv.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY Qaa.
Import Parameters.
Import Qr9 QoR QaK QgM.
Import QaX QAT QaO QbX QAr QVU QgV.
Import QaPm QaPn QaLp QaMK QRE QyY QaPb QaLf.
Lemma Yccj {F}(s:state 64 F)h hp live kinds key len pl name:YeC s h hp live kinds key len ->w2n pl<w2n len ->Ya s name key ->Ya s(strlit "pl")pl ->exists i,i<16/\eval s(YcKJ name)=Some(ValWord(n2w i)).
Proof.
intros Buf Less K L;pose proof(proj2(YcXz s h hp live kinds key len Buf)_ Less)as Byte;rewrite n2w_w2n in Byte.
destruct(Ybp6 s(key+pl)%w Byte)as(i&Range&V);exists i;split;[exact Range|].
unfold YcKJ;rewrite(YcK5 _ _(key+pl)%w);[exact V|cbn[eval extra.OPT_MMAP];rewrite K,L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Theorem Ycck(track:bool) {F}(s t:state 64 F)h hp live kinds hdr br child i idx name:YdA s h hp live kinds ->live br ->kinds br=branch_block ->YfX live child ->(YkA track)s hdr ->w2n hdr<=w2n h ->i<16 ->eval s idx=Some(ValWord(n2w i)) ->Ya s(strlit "br")br ->Ya s name child ->evaluate(Ybcc idx name,s)=(None,t) ->YdA t h hp live kinds/\(YkA track)t hdr/\(forall k l,YeC s h hp live kinds k l ->YeC t h hp live kinds k l) /\locals t=locals s.
Proof.
intros P In Kind V T Low Small I Br Ch E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YcLQ s t h hp live kinds br i child addr(Var Local name)P In Kind Small V A Ch E)as(Pt&Buf).
destruct(YbT s t addr(Var Local name)(slot_address br i)child A Ch E)as(_&_&Away);destruct(Ybr _ _ _ _ E)as(Loc&Gl).
pose proof P as(_&_&_&_&_&_&_&_&_&Above&_&Blocks&_);pose proof(proj1 Blocks br In)as Fit;rewrite Kind in Fit;cbn[Yc6]in Fit;specialize(Above br In).
split;[exact Pt|split;[apply((Y84 track)s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Cap;apply Away;intros ->;unfold slot_address in Cap;rewrite Yq in Cap by(pose proof(w2n_lt hp);lia);lia]|exact(conj Buf Loc)]].
Qed.
Definition Yccl {F} := @Ycck true F.
End QaRv.
Module QaRw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 Qaa.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QaLp QF0 QaRv QaQG QaOT QaMP QaPl QAr QRE QcN.
Theorem Yccm {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKL s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->YfX live child ->YeC s h hp live kinds seg sl ->w2n pl<w2n sl ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "br")br ->Ya s(strlit "child")child ->Ya s(strlit "seg")seg ->Ya s(strlit "sal")(sl-pl)%w ->Ya s(strlit "pl")pl ->evaluate(YcKL,s)=(None,t) ->YIK s t h hp live kinds br branch_block/\YcO t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Run.
let q:=eval hnf in YcKL in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args(Ybcc(YcKJ(strlit "seg"))(strlit "ex")),s)=(None,t))in Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeC s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(YcLe _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':Ya en(strlit "nib")(seg+off)%w/\Ya en(strlit "nlen")(sl-off)%w/\Ya en(strlit "child")child).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&C).
pose proof(YcWE start en u h hp live kinds(seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(YcZB start en u h hp live kinds(seg+off)%w(sl-off)%w child val M B Enter Pool Suf N L C Valid Alloc)as(-> &Pu&Bu).
destruct(YcYG en u h hp live kinds _ extension_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "ex")hp/\Ya after(strlit "seg")seg/\Ya after(strlit "pl")pl)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Ex&Seg2&Pl2);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Yccj after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i&Small&Idx).
destruct(Yccl after fin h nh more ks hdr br hp i(YcKJ(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRw.
Module QaRx.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QAT QaLp QF0 QaRv QaMP QaPl QAr QRE QcN QaPd QaMJ.
Theorem Yccn {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKM s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->YeC s h hp live kinds rk rl ->w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "br")br ->Ya s(strlit "idx")(n2w i) ->Ya s(strlit "rk")rk ->Ya s(strlit "kal")(rl-pl)%w ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(YcKM,s)=(None,t) ->YIK s t h hp live kinds br branch_block/\YcO t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Run.
let q:=eval hnf in YcKM in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(Ybcc(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&val&u&fin&Args&Look&Enter&Alloc&_&Site&Store& ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in*end.
set(off:=(pl+n2w 1)%w).
assert(Suf:YeC s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(YcLe _ _ _ _ _ _ _ _ Buf);unfold off;rewrite Yq by(pose proof(w2n_lt rl);lia);lia).
assert(Args':Ya en(strlit "nib")(rk+off)%w/\Ya en(strlit "nlen")(rl-off)%w/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,off,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N&L&P&Len).
destruct(YcY3 start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_&_&Tu&_).
destruct(YcLO start en u h hp live kinds(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf N L P Len Alloc)as(-> &Pu&Bu).
destruct(YcYG en u h hp live kinds _ leaf_block Pool Pu Bu)as(nh&more&ks&P2&Fresh&_&Grow&Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Loc:Ya after(strlit "br")br/\Ya after(strlit "lf")hp/\Ya after(strlit "idx")(n2w i))by(unfold after,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2&Lf&Id);destruct(Grow br Live)as(B2&K2);rewrite Kind in K2.
destruct(Yccl after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf&Tf&Last&_).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End QaRx.
Module QaRy.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgX QaN QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QB3 QAT QaLp QZH QaB Qgh QaRx QaRv QaML QaOQ QRE QaPl QcN QAr.
Theorem Ycco {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcKK s ->YdA s h hp live kinds ->live br ->kinds br=branch_block ->YeC s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->YcO s hdr ->Ya s(strlit "br")br ->Ya s(strlit "rk")rk ->Ya s(strlit "rl")rl ->Ya s(strlit "pl")pl ->Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")size ->evaluate(YcKK,s)=(Some(panSem.Return ret),t) ->ret=ValWord br/\YIK s t h hp live kinds br branch_block/\YcO t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(kal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl Body)as(u&Choice&Return)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as Site.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "vptr")ptr/\Ya en(strlit "vlen")size).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE&Pe&Ve).
assert(BrU:Ya u(strlit "br")br).
{ unfold Ya;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(Ybg(strlit "br")p eq_refl _ _ _ Choice I)end;exact BrE. }
destruct(YmR u _(Var Local(strlit "br"))br ret BrU Return)as(-> & ->);split;[reflexivity|].
assert(Args:Ya en(strlit "rk")rk/\Ya en(strlit "pl")pl/\Ya en(strlit "kal")(rl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K&PlE&Kal);pose proof(branch_guard en _(rl-pl)%w(n2w 0)Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(Yrw _ _ _ _ G)in Choice.
destruct(YcLS en u h hp live kinds br(strlit "vptr")(strlit "vlen")ptr size Pool In Kind BrE Pe Ve Choice)as(nh&more&ks&Pf&Member&Kbr&_&Grow&Keep).
split;[exists nh,more,ks;auto 7|exact(YcW9 en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(Ynk _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite<-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(YwI _ _ _ _ _ _ _ _ AtDec Choice)as(iw&last&ReadI&AtSeq&Run& ->).
destruct(Yccj en h hp live kinds rk rl pl(strlit "rk")Buf Less K PlE)as(i&Small&I);change(eval en(YcKJ(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as<-.
destruct(Ya5 _ _ _ _ Run)as(z&Check&Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in*end.
pose proof(YIy _ _ inner z(YN _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:Ya inner(strlit "br")br/\Ya inner(strlit "idx")(n2w i) /\Ya inner(strlit "rk")rk/\Ya inner(strlit "kal")(rl-pl)%w/\Ya inner(strlit "pl")pl/\Ya inner(strlit "vptr")ptr/\Ya inner(strlit "vlen")size)by(unfold inner,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI&Id&Ki&Ka&PlI&Pi&Vi);exact(Yccn start inner last h hp live kinds hdr br rk rl pl i ptr size M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Alloc).
Qed.
End QaRy.
Module QaRz.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QgM.
Import asm.
Import QB3 QAT QaLp QZH QaB QaLr QaRQ QaRw QaRy QaRv QaPl QAr QRE QcN.
Theorem Yccp {F}(start:state 64 F)h hdr:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YcbB start h hdr.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(sal&fin&Read&Sh&SeqAt&Body& ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl Body)as(u&Direct&Rest)end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl Rest)as(z&Wrap&Last)end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _))as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct))as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _))as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap))as LastAt.
assert(L:Ya en(strlit "br")br/\Ya en(strlit "child")child/\Ya en(strlit "seg")seg/\Ya en(strlit "pl")pl/\Ya en(strlit "sal")(sl-pl)%w)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be&Ce&Seg&PlE&Sal).
assert(First:YdA u h hp live kinds/\YcO u hdr/\forall k l,YeC s h hp live kinds k l ->YeC u h hp live kinds k l).
{ destruct(YcKP start en u _ _ _ DirAt Direct)as[(_&Put)|(_&Skip)].
- destruct(Yccj en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i&Small&Id).
destruct(Yccl en u h hp live kinds hdr br child i(YcKJ(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu&Tu&Keep&_);auto.
- rewrite evaluate_eqn in Skip;injection Skip as<-;auto. }
destruct First as(Pu&Tu&KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in*end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in*end.
assert(Ku:forall k w,framed k direct=true ->Ya en k w ->Ya u k w)by(intros k w Fd H;unfold Ya;rewrite(Ybg k direct Fd _ _ _ Direct I);exact H).
assert(Second:YIK u z h hp live kinds br branch_block/\YcO z hdr).
{ destruct(YcKP start u z _ _ _ WrapAt Wrap)as[(Act&Alloc)|(_&Skip)].
- exact(Yccm start u z h hp live kinds hdr br child seg sl pl M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku(strlit "br")_ eq_refl Be)(Ku(strlit "child")_ eq_refl Ce)(Ku(strlit "seg")_ eq_refl Seg)(Ku(strlit "sal")_ eq_refl Sal)(Ku(strlit "pl")_ eq_refl PlE)Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as<-;split;[exists hp,live,kinds;auto 8|exact Tu]. }
destruct Second as((nh&more&ks&Pz&Bz&Kz&Grow&KeepZ) &Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->Ya s k w ->Ya z k w).
{ intros k w Fd Fw Ne H;unfold Ya;rewrite(Ybg k wrap Fw _ _ _ Wrap I),(Ybg k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(Ycco start z fin h nh more ks hdr br rk rl pl ptr size ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf))Rem Low Tz(K(strlit "br")_ eq_refl eq_refl ltac:(discriminate)Br)(K(strlit "rk")_ eq_refl eq_refl ltac:(discriminate)Rk)(K(strlit "rl")_ eq_refl eq_refl ltac:(discriminate)Rl)(K(strlit "pl")_ eq_refl eq_refl ltac:(discriminate)Pl)(K(strlit "vptr")_ eq_refl eq_refl ltac:(discriminate)P)(K(strlit "vlen")_ eq_refl eq_refl ltac:(discriminate)V)Last)as(R& (nh2&final&tags&Pf&Bf&Kf&Grow2&KeepF) &Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Bf|split;[exact Kf|split]]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1&X);destruct(Grow2 n H1)as(H2&Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
End QaRz.
Module QaS0.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaC Qk6 QQ.
Import lemmas.
Import Quu QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QgX QaC QI2 QgM.
Import QaX QAT QbX QAr Q8T QRE QaMR QgM Qa6E QSg Quu QaP3 QcN QaMZ QI2 QaRu QaRz QaRB QaR0 QaLj QaFn QaPl.
Theorem Yccq {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yqt s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->Ya s(strlit "go")(n2w 0) ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(Yqt,s)=(None,t) -> (exists r tag,Ya t(strlit "r")r/\Ya t(strlit "go")(n2w 0) /\YIK s t h hp live kinds r tag/\YcO t hdr) \/ (let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in YdA t h hp live kinds/\YcO t hdr/\YeC t h hp live kinds key len/\Ya t(strlit "r")node/\Ya t(strlit "go")(n2w 1) /\Ya t(strlit "next_slot")slot/\Ya t(strlit "next_node")child/\YfX live child/\ forall a,YZ8 live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf(Ky&Ln&Le&V&VL)Bound Go Low Table E;pose proof Pool as(out&dst&sec&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2)in Tag;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(branch_guard s _ node(n2w 0)N)as G;destruct(bool_decide(node=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in Yqt in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t))in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G))as AtK end.
rewrite(Ynk _ _ _ _ G)in E;destruct(YwI _ _ _ _ _ _ _ _ AtK E)as(val&z&Read&Inner&Run& ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(YxK s node 0(n2w 2)val N Cell Read)as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Run)as(x&Reject&Rest).
assert(K:Ya en(strlit "k")(n2w 2))by reflexivity.
destruct(YcHD en x(n2w 2)C K Reject)as(_& ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject))as AtSeq.
destruct(Ya5 _ _ _ _ Rest)as(u&W&Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W))as AtIf.
assert(Ne:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply Y3Y;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof(YcX5 en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(YcLz en u h hp live kinds node C Pool In Ne W)as(Post&Loc&KeepBuf).
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Loc;exact Ne).
assert(Ku:Ya u(strlit "k")(n2w 2))by(unfold Ya;rewrite Loc;exact K).
pose proof(branch_guard u _(n2w 2)(n2w 1)Ku)as T1;pose proof(branch_guard u _(n2w 2)(n2w 2)Ku)as T2.
rewrite(Ynk _ _ _ _ T1),(Yrw _ _ _ _ T2)in Choice.
assert(Args:Yk0 u key len level ptr size)by(unfold Yk0,Ya;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:Ya u(strlit "go")(n2w 0))by(unfold Ya;rewrite Loc;exact Go).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _(If ?g ?yes(If ?f ?m ?n))_=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes(If f m n)u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
destruct(Ycci start u z h hp live kinds hdr node key len level ptr size M B(Yccp start h hdr M B Low)Ext Post In Kind(KeepBuf _ _ Buf)Nu Args Off Bound Low Tu Choice)as[(r&tag&R&Done& (nh&more&ks&Pf&Hit&Kr&Grow&Bf) &Tf)|(R&On&Ns&Nc&Valid&Mem&Gl)].
- left;exists r,tag;split;[apply YcJ;[discriminate|exact R]|split;[apply YcJ;[discriminate|exact Done]|split;[exists nh,more,ks;split;[exact Pf|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]|exact Tf]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D&_&BE&_);destruct(YSo u z h hp live kinds Mem Gl D BE)as(Pz&Bz).
assert(Tz:YcO z hdr)by(apply(YqT u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
right;cbv zeta;change(memory(YcX s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply YcJ;[discriminate|exact R]|split;[apply YcJ;[discriminate|exact On]|split;[apply YcJ;[discriminate|exact Ns]|split;[apply YcJ;[discriminate|exact Nc]|split;[exact Valid|]]]]]]]].
intros a Hit;destruct(Ybiu en u node C Ne W)as(_&Away).
pose proof Pool as(_&_&_&_&_&_&_&_&_&_&_&Blocks&_).
pose proof(YcKA(w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia)Blocks In(Ycao _ _ _ Hit))as Out;apply Away;unfold Ybv1 in Out;tauto.
Qed.
End QaS0.
Module QaS1.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ QaN QaC Qk6 QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9.
Import Parameters.
Import Qr9 QoR QaC QaN QgM.
Import QaX QAT QbX QgM Qa6E Qa6F Qns QdH QbC QaMZ QcN QRE QAr QaRO QaS0 Q8T.
Theorem Yccr {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->Ya s(strlit "node")node ->Ya s(strlit "slot")oldslot ->Ya s(strlit "result")root ->insertion_parent live kinds root oldslot ->(oldslot=n2w 0 \/memory s oldslot=Word node) ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(Ydi,s)=(None,t) -> (exists r,Ya t(strlit "go")(n2w 0) /\Ya t(strlit "result")r/\path_returned_root t h r/\YcO t hdr) \/ (let next:=(node+n2w 48)%w in let child:=theWord(memory t next)in exists pub,live pub/\Ya t(strlit "result")pub/\ YdA t h hp live kinds/\YcO t hdr/\YeC t h hp live kinds key len/\ Ya t(strlit "go")(n2w 1) /\Ya t(strlit "slot")next/\Ya t(strlit "node")child/\YfX live child).
Proof.
intros M Base At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4(let val:=fresh "value" in let fin:=fresh "after" in destruct(YwI _ _ _ _ _ _ _ _ At E)as(val&fin&_&Next&Inner& ->);clear E At;rename Inner into E;rename Next into At).
destruct(Ya5 _ _ _ _ E)as(mid&Reset&Rest);destruct(Ya5 _ _ _ _ Rest)as(z&Choice&Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset))as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _))as Site.
destruct(Yc5 _ _ _ _ Reset)as(v& [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry)in*end.
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:Yk0 en key len level ptr size)by(unfold en,Yk0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(Yccq start en z h hp live kinds node key len level ptr size hdr M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as Act.
assert(Sz:Ya z(strlit "slot")oldslot/\Ya z(strlit "result")root).
{ split;unfold Ya;[rewrite(Ybg(strlit "slot")Yqt eq_refl _ _ _ Choice I)|rewrite(Ybg(strlit "result")Yqt eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(YN _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in*end.
assert(Go:forall w,Ya z(strlit "go")w ->Ya fin(strlit "go")w)by(intros w H;unfold Ya;rewrite(Ybg(strlit "go")YUl eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r&tag&R&Off& (nh&more&ks&Pz&Hit&Kr&Grow&Bz) &Tz)|(Pz&Tz&Bz&R&On&Ns&Nc&Valid&OldCells)].
- destruct(Ycb8 z fin h nh more ks hdr root oldslot r C Pz Tz Low(Ycb6 _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&_).
left;exists pub;split;[repeat(apply YcJ;[discriminate|]);exact(Go _ Off)|split;[repeat(apply YcJ;[discriminate|]);exact Res|split;[apply Y3Y;exists nh,more,ks;exact(conj Pf(or_intror Live))|exact Tf]]].
- destruct(Ycb8 z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub&Live&Res&Pf&Tf&Bf&Mem&Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_&Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf&Cf).
right;cbv zeta;exists pub;change(memory _)with(memory fin);rewrite Same.
split;[exact Live|split;[repeat(apply YcJ;[discriminate|]);exact Res|split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _ Bz)|split;[repeat(apply YcJ;[discriminate|]);exact(Go _ On)|split;[repeat(apply YcJ;[discriminate|]);exact Sf|split;[repeat(apply YcJ;[discriminate|]);exact Cf|exact Valid]]]]]]]].
Qed.
End QaS1.
Module QaS2.
Import QaOO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ Qr9 QyY.
Import Parameters.
Import Qr9 QoR QgM.
Import QaX QAT QbX QgM Qns QdH QaMZ QcN QRE QAr QyY QaR0 Q8T QaRF QaRN QaRC QaS1 QaMU.
Definition Yccs {F}(s:state 64 F)h hdr:=exists r,Ya s(strlit "go")(n2w 0) /\Ya s(strlit "result")r/\path_returned_root s h r/\YcO s hdr.
Definition Ycct(track:bool) {F}(s:state 64 F)h hp live kinds hdr key len:=exists root slot child,live root/\Ya s(strlit "result")root/\YZ8 live kinds slot/\Ya s(strlit "slot")slot/\ YfX live child/\Ya s(strlit "node")child/\memory s slot=Word child/\Ya s(strlit "go")(n2w 1) /\ YdA s h hp live kinds/\(YkA track)s hdr/\YeC s h hp live kinds key len.
Definition Yccu {F} := @Ycct true F.
Theorem Yccv {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydi s ->YdA s h hp live kinds ->live root ->YfX live node ->Ya s(strlit "node")node ->Ya s(strlit "slot")slot ->Ya s(strlit "result")root ->YZ8 live kinds slot ->memory s slot=Word node ->YeC s h hp live kinds key len ->Yk0 s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->YcO s hdr ->evaluate(Ydi,s)=(None,t) ->Yccs t h hdr \/Yccu t h hp live kinds hdr key len.
Proof.
intros M B Site P Live Child N Sl R Parent Cell Buf Keys Bound Low T E.
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact(Ycaw start s t h hp live kinds hdr root slot key len level ptr size M B Site P Live N Sl R Parent Buf Keys Bound Low T E).
- destruct Child as[Z|In];[contradiction|];pose proof P as(_&_&_&_&_&_&_&_&_&_&_&_&Graph&_);pose proof(proj1(Graph node In))as Tag.
destruct(kinds node)eqn:Kind.
+exfalso;apply(YcLp s t node(YN _ _(proj1 M)_ _ Site)N Nz E);exact Tag.
+left;exists root;exact(Ycb5 start s t h hp live kinds hdr root slot node key len level ptr size M B Site P Live In Kind Nz N Sl R Parent Buf Keys Bound Low T E).
+destruct(Yccr start s t h hp live kinds hdr root slot node key len level ptr size M B Site P In Kind Nz N Sl R(or_intror(conj Live Parent))(or_intror Cell)Buf Keys Bound Low T E)as[Done|(pub&V&Res&Pf&Tf&Bf&Go&Slot&Nd&Link)].
*left;exact Done.
*right;set(next:=(node+n2w 48)%w)in*;exists pub,next,(theWord(memory t next));split;[exact V|split;[exact Res|split;[exists node;split;[exact In|left;auto]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
+destruct(Ycar start s t h hp live kinds hdr root slot node key len level ptr size M Site P In Kind Nz N Sl R Parent Cell Buf Keys Bound Low T E)as(Pf&Tf&Bf&Res& [Off|(i&Small&Go&Slot&Nd&Link)]).
*left;exists root;split;[exact Off|split;[exact Res|split;[apply Y3Y;exists hp,live,kinds;exact(conj Pf(or_intror Live))|exact Tf]]].
*right;set(next:=slot_address node i)in*;exists root,next,(theWord(memory t next));split;[exact Live|split;[exact Res|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End QaS2.
Module QaS3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QgM Qns QdH Qd0.
Import QaR8 QAr QaRD QaS2.
Theorem Yccw {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Ycas start h hdr lower.
Proof.
intros M B Low s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds root slot node key len level ptr size At Go Res Sl N Cell Pool Table Root Node Parent Buf Keys Bound E Time.
assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Yccv start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size M B Site Pool Root Node N Sl Res Parent Cell Buf Keys Bound Low Table Row)as[(r&Off&R&Pr&Tt)|(pub&next&child&Vpub&Result&Slot&Sl0&Ch&Nd&Link&On&P&T&KeyB)].
+assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While Yd1 Ydi)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(Ycaj start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydi=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybg name Ydi Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
exact(IH(clock u)ltac:(lia)u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd Link P T Vpub Ch Slot KeyB(conj K(conj L(conj Lv(conj V Size))))Fit E Time).
Qed.
End QaS3.
Module QaS4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN QaOz QaL8 Q8T QaM0 QaS.
Definition Yccx {F}(start:state 64 F)h hdr lower:=forall s t old,reached QG.entry_call start Ys5 s ->Ya s(strlit "m")h ->Ya s(strlit "root")old ->old<>n2w 0 ->memory s h=Word old ->YL7 s h -> (theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3) ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->evaluate(Ys5,s)=(None,t) ->lower<=clock t ->path_replacement t h/\YcO t hdr.
End QaS4.
Module QaS5.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QAr QRE QaMZ QR5 QgM QdH QaM5 QaM4 QaR9 QaS4.
Theorem Yccy {F}(start:state 64 F)h hdr lower:mapped start ->Ycak start h hdr lower ->Yccx start h hdr lower.
Proof.
intros M Body s t node At H Old Nz Cell Own Tag Floor Table E Time;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YB6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
destruct(YcKr s h Own)as(key&len&Pair&hp&out&dst&root&sec&live&kinds&Layout&Data&Upper).
destruct Layout as(Ptr&Hash&Idx&Room&Low&KLow&Above& (Root&Secure) &Blocks&Graph&Valid&Paths&High).
rewrite Cell in Root;injection Root as<-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as V;destruct Tag as[Tag|Tag];rewrite Tag in V;destruct(kinds node);try discriminate V;auto).
assert(Pool:YdA s h hp live kinds)by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:YeC s h hp live kinds key len)by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr"))as[p|],(FLOOKUP(locals s)(strlit "vlen"))as[l|];try discriminate Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn[List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;subst;clear H|H:list.LIST_REL _[]_|- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _=shape_of _|- _=>cbn[snd]in H end.
destruct(YfI p ltac:(congruence))as(ptr& ->);destruct(YfI l ltac:(congruence))as(size& ->).
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:Yk0 entry key len(n2w 0)ptr size)by(unfold entry,Yk0,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Ycal start entry z h hp live kinds node key len ptr size v hdr lower Body Visit N Pool In Nz Kind Buf Keys Table Run Time)as(r& -> &GraphRoot&Tab).
split;[|exact Tab];eapply(YcKo _ h r);[| |exact GraphRoot];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End QaS5.
Module QaS6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN QaOz QaMZ QAr Q8T QRE Qns Qjb.
Definition Yccz {F}(start:state 64 F)h hdr lower:=forall s t hp live kinds node key len ptr size,reached QG.entry_call start(While Yd1 Ydi)s ->Ya s(strlit "node")node ->Ya s(strlit "result")(n2w 0) ->Ya s(strlit "slot")(n2w 0) ->Ya s(strlit "go")(n2w 1) ->YdA s h hp live kinds ->live node ->node<>n2w 0 ->kinds node=extension_block ->YeC s h hp live kinds key len ->Yk0 s key len(n2w 0)ptr size ->YcO s hdr ->evaluate(While Yd1 Ydi,s)=(None,t) ->lower<=clock t ->exists r,Ya t(strlit "result")r/\path_returned_root t h r/\YcO t hdr.
End QaS6.
Module QaS7.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR Qjb.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT QbX QgM Qns QdH Qd0.
Import QaR8 QAr QaS3 QaS1 QaS6.
Theorem Ycd0 {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->Yccz start h hdr lower.
Proof.
intros M B Low s t hp live kinds node key len ptr size At N Res Slot Go Pool In Nz Kind Buf Keys Table E Time.
assert(G:eval s Yd1=Some(ValWord(n2w 1)))by(cbn[Yd1 Yvt eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydi,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfU Ydi eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydi(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(Yccr start(dec_clock s)u h hp live kinds hdr(n2w 0)(n2w 0)node key len(n2w 0)ptr size M B Site Pool In Kind Nz N Slot Res(or_introl eq_refl)(or_introl eq_refl)Buf Keys(N.le_0_l _)Low Table Row)as[(r&Off&R&Ready&Tab)|(pub&Member&R&P&T&KeyB&On&Sl&Nd&Ch)].
+assert(Stop:eval u Yd1=Some(ValWord(n2w 0)))by(cbn[Yd1 Yvt eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exists r;auto.
+assert(Next:reached QG.entry_call start(While Yd1 Ydi)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(Ycaj start u M B Next On)as(k&l&lev&floor&v&n&K&Lv&L&V&Size&Slice&Fit).
assert(Keep:forall name w,framed name Ydi=true ->Ya s name w ->Ya u name w)by(intros name w Fr H;unfold Ya;rewrite(Ybg name Ydi Fr _ _ _ Row I);exact H).
destruct Keys as(K0&L0&_&V0&S0).
assert(KU:=Keep(strlit "key")key eq_refl K0);assert(LU:=Keep(strlit "klen")len eq_refl L0).
unfold Ya in KU,K,LU,L;rewrite K in KU;injection KU as<-;rewrite L in LU;injection LU as<-.
set(slot:=(node+n2w 48)%w)in*;set(child:=theWord(memory u slot))in*.
apply(Yccw start h hdr lower M B Low u t hp live kinds pub slot child k l lev v n Next On R Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact Member|exact Ch|exists node;split;[exact In|left;auto]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End QaS7.
Module QaS8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QaL3 QaPT Qai QaP1 QaPQ QaQu QaS7 QaS3 QaRD QaS5 QaS4.
Theorem Ycd1 {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcXg start h hdr lower.
Proof.
intros M B Low Prior Saved.
assert(Ins:Yccx start h hdr lower).
{ apply(Yccy start h hdr lower M).
intros s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz[Kind|Kind]Buf Args T Loop Bound.
- exact(Ycd0 start h hdr lower M B Low s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz Kind Buf Args T Loop Bound).
- exact(Ycat start s t h hp live kinds hdr node key len(n2w 0)ptr size lower M B Low(Yccw start h hdr lower M B Low)Hit Go Slot N P T In Kind Nz Buf Args(N.le_0_l _)Loop Bound). }
intros del s t old;destruct del;cbv zeta;intros Hit H N Nz Cell Graph Tag Alloc Tab E Time.
- exact(YcZz start s t h old hdr lower M B Prior Saved Hit H N Graph Cell Low Tab E Time).
- apply(Ins s t old Hit H N Nz Cell Graph);tauto.
Qed.
Theorem Ycd2 input ctxt s0 k head t hdr h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n hdr<=w2n h ->reached QG.entry_call start YtR head ->YcX3 head hdr h ->evaluate(YtR,head)=(None,t) ->lower<=clock t ->YcX3 t hdr h.
Proof.
intros D start Prior Saved Low Hit Inv E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(YcXk input ctxt s0 k head t hdr h lower D Prior Saved(Ycd1 start h hdr lower M(Yaa _ _ _ D)Low Prior Saved)Low Hit Inv E Time).
Qed.
End QaS8.
Module QaS9.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT Qax QaS QaL3 QbX QaY Qgh QaT.
Import SourceSemantics.
Import Qgh QaB Qa1.
Local Opaque guestAst Yi evaluate.
Import QAr Qax Qpy QZH QaOd QaL3 Qak Qae Qex QaA QpL.
Theorem Ycd3 {F}(s t:state 64 F)mark ret:code s=Yi ->Yn s mark ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->Yn t mark.
Proof.
intros C Hp E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&_&Look&Run&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(av&body&ps&sh&h&fin&end_&_&_&New&Body& ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&final&_&Phase& ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in*end.
assert(Mk:Ya head(strlit "mark")mark)by(unfold head,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq YtR index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(YtR,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfU YtR eq_refl _ _ _ Loop)as Bad;contradiction. }
assert(Mp:Ya post(strlit "mark")mark)by(unfold Ya;rewrite(Ybg(strlit "mark")YtR eq_refl head post None Loop Logic.I);exact Mk).
destruct(YaG(Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")])_ post final ret eq_refl Phase)as(after&Root&Rest).
destruct(YaG(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])_ after final ret eq_refl Rest)as(released&Release&End).
assert(Ma:Ya after(strlit "mark")mark)by(unfold Ya;rewrite(Yil _ _ _ _ Root);exact Mp).
assert(Ca:code after=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Root),(evaluate_code_invariant _ _ _ _ Loop);change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ New);exact C).
destruct(YbVx after released mark Ca Ma Release)as(_&_&Gr).
destruct(YmR released final(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
change(Yn released mark);unfold Yn;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ycd4 {F}(s t:state 64 F)args low:code s=Yi ->YaJ low(globals s) ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")args,s)=(None,t) ->YaJ low(globals t).
Proof.
intros C(mark&Hp&B)E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&mid&_&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->;exists mark;split;[exact(Ycd3(set_locals ls(dec_clock s))mid mark rv C Hp Body)|exact B].
Qed.
End QaS9.
Module QaSA.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN QQ.
Import lemmas.
Import Qd0 QoR.
Import Parameters.
Import QoR QaQ Qwp QaS.
Import Parameters.
Import QoR QaN QgM.
Import QaX QAT Qwp QaS QaL1 QaL3 QcN QQ QbX Qaw Qgh QaT Qah.
Import SourceSemantics.
Import Qgh.
Local Opaque guestAst Yi evaluate.
Import QB3 QAr Qpy QZH QaOd QaL3 Qai QLW Qak QaOj QaS8 QaP1 QWU QaL1 Qwp Qex.
Theorem Ycd5 input ctxt s0 k s t hdr dst lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcWf start h hdr en) ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->Ya s(strlit "out")dst ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcO t hdr.
Proof.
intros D start At Prior Saved Fill(mark&Hp&Low&Fit)Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&X&Site&Tail& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YPK Look)as ->.
destruct(YmR(set_locals ls(dec_clock s))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site Tail)as(av&body&ps&sh&h&fin&end_&A&L&Ent&New&_&Init&Body& ->).
cbn in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcGH inside fin mark _ _ h C Hp Fit R S New)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(YcIY start u M B Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcO u hdr).
{ apply(YqT s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v&final&Read&_&To&Phase& ->).
set(head:=set_var(strlit "i")v u)in*.
change(evaluate(Seq YtR index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(YtR,head))as[[r|]post]eqn:Loop.
{ injection Phase as ->_;pose proof(YfU YtR eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:YcX3 head hdr mark).
{ split;[exact(YcKc u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(Head:reached QG.entry_call start YtR head)by(eapply reached_child;[exact To|apply seq_left_run]).
assert(Post:reached QG.entry_call start index_root_tail post)by(eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(Ycd2 input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph&Tpost&Handle).
assert(O:Ya head(strlit "out")dst)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:Ya head(strlit "mark")mark)by(unfold head,u,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
apply(YcWg start post final mark hdr dst mark ret lower M B Low(Fill mark Low)Post Graph Handle);try assumption.
- unfold Ya;rewrite(Ybg(strlit "out")YtR eq_refl head post None Loop Logic.I);exact O.
- unfold Ya;rewrite(Ybg(strlit "mark")YtR eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End QaSA.
Module Qi8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import QaS Qqp Qfd.
Import QiG QaO3 QaM QhZ Qep Qac.
Definition Ycd6(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "txr" /\ f=strlit "alloc")|_=>false end.
Definition Ycd7:=match prefix_target Ycd6[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition tx_root_allocation:=DecCall(strlit "txr")One(strlit "alloc")[panLang.Const(n2w 32)]Ycd7.
Definition Ycd8(p:prog 64):=match p with Seq(panLang.Call _ f[_;_;Var Local k])_=>bool_decide(f=strlit "build_mpt_indexed" /\ k=strlit "txr")|_=>false end.
Example tx_root_steps:prefix_target Ycd6[]byte_tail=Some tx_root_allocation/\ prefix_target Ycd8[strlit "txr"]Ycd7=Some indexed_transactions/\ forallb(YaD Ycd6 writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycd9 {F}(s t:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached YgG s indexed_transactions pre/\ evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "txr")dst/\ w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct tx_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb9Y _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached YgG s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Yom YgG s(w2n hdr) (proj1 M)_ Ycd6 Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaR _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcUr s entry z YgG(strlit "txr")Ycd7 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qi8.
Module QhI.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbN Qav QN QT QWx Qbs.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_spine(p:prog 64):bool:=if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_spine b|Dec _ _ _ b=>checked_spine b|DecCall _ _ f _ b=>allowed f&&checked_spine b|_=>false end.
Hypothesis closed:forallb(YaD mark allowed)(functions guestAst)=true.
Lemma YX0 {F} p:checked_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya3 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfE _ _ _ _ C Edge)as Cu;cbn[checked_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso;first[pose proof(YaR mark allowed closed _ _ _ _ Cu L Tail);congruence|pose proof(YaR mark allowed closed _ _ _ _ Cu R Tail);congruence].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaR mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply Yxi;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaR mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem YcdA {F} p(s u v:state 64 F)goal:checked_spine p=true ->code s=Yi ->mark goal=true ->reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply YbAy;[exact(YX0 p Q s u goal C A Mark)|exact(YX0 p Q s v goal C B Mark)].
Qed.
End Spine.
End QhI.
Module QiJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qep QiG Qi8 QhI.
Definition YcdB f:=negb(bool_decide(f=strlit "payload_header" \/f=strlit "run_attempt" \/f=strlit "verify_stateless_new_payload" \/f=strlit "main" \/f=strlit "attempt_l1" \/f=strlit "attempt_l2" \/f=strlit "attempt_l3" \/f=strlit "attempt_l4" \/f=strlit "attempt_l5" \/f=strlit "attempt_l6" \/f=strlit "attempt_l7")).
Example header_trie_single_site:forallb(YaD Ycd8 YcdB)(functions guestAst)=true/\ checked_spine Ycd8 YcdB YgG=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YcdC {F}(s t pre:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->reached YgG s indexed_transactions pre ->exists dst,Ya pre(strlit "txr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run At.
destruct(Ycd9 s t hdr ret M H Cap Run)as(p&last&dst&Site&_&Facts).
assert(U:p=pre)by(eapply(YcdA Ycd8 YcdB(proj1 header_trie_single_site)YgG s p pre indexed_transactions(proj2 header_trie_single_site) (proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End QiJ.
Module QaSB.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qax QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH Qae QgV Qad Qax.
Definition YcdD:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nwd");panLang.Const(n2w 16)];panLang.Const(n2w 16)].
Definition YcdE:=Call(Some(Some(Global,strlit "wd_rlp_slices"),None))(strlit "alloc")[YcdD].
Theorem YcdF {F}(s t:state 64 F)hp n:code s=Yi ->Yn s hp ->Ya s(strlit "nwd")n ->evaluate(YcdE,s)=(None,t) ->let bytes:=((n*n2w 16)+n2w 16)%w in let next:=Yac hp bytes in globals t=(globals s|+ (strlit "heap_ptr",ValWord next)) |+ (strlit "wd_rlp_slices",ValWord hp) /\ locals t=locals s/\memory t=memory s/\w2n next<=w2n Yy/\(w2n hp<=w2n Yy ->w2n hp+w2n bytes<=w2n next).
Proof.
intros C Hp N E;cbn zeta.
assert(A:eval s YcdD=Some(ValWord((n*n2w 16)+n2w 16)%w)).
{ unfold YcdD;cbn[eval extra.OPT_MMAP];rewrite N;reflexivity. }
unfold YcdE in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Bytes:Ya entry(strlit "n")((n*n2w 16)+n2w 16)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 entry z _ _ C Bytes B)as(base&At&Room&Lim& -> &Mem&G).
change(Yn s base)in At;unfold Yn in Hp,At;rewrite Hp in At;injection At as<-.
split;[change((globals z|+ (strlit "wd_rlp_slices",ValWord hp))=(globals s|+ (strlit "heap_ptr",ValWord(Yac hp((n*n2w 16)+n2w 16)%w))) |+ (strlit "wd_rlp_slices",ValWord hp));rewrite G;reflexivity|split;[reflexivity|split;[exact Mem|auto]]].
Qed.
End QaSB.
Module QaSC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaS QcN QQ QbX QaT.
Import SourceSemantics.
Import QTP QaB.
Local Opaque guestAst Yi evaluate.
Import QB3 QAr Qpy QZH Qae Qh7 QgV Qad Qdd QaSB.
Definition YcdG:=match Yyu with Dec _ _ _(Seq _(Dec _ _ _ q))=>q|_=>panLang.Skip end.
Definition YcdH:=match YcdG with Seq p _=>p|_=>panLang.Skip end.
Definition YOs:=match YcdG with Seq _ q=>q|_=>panLang.Skip end.
Theorem YcdI {F}(s t:state 64 F)hdr dst ret:mapped s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->evaluate(Yyu,s)=(Some(panSem.Return ret),t) ->exists n base next head last,reached Yyu s YcdG head/\evaluate(YcdG,head)=(Some(panSem.Return ret),last) /\ eval s(YjY(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\ FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yn head next/\ w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yy/\ memory head=memory s/\(YcO s hdr ->YcO head hdr).
Proof.
intros M(base&Hp&Low&Cap)Dest E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(v&z&Read&_&Site&Body& ->).
destruct(YgT _ _ _ Read)as(n& ->).
set(en:=set_var(strlit "nwd")(ValWord n)s)in*.
destruct(YaG YcdE _ en z ret eq_refl Body)as(u&Alloc&Tail).
assert(N:Ya en(strlit "nwd")n)by reflexivity.
destruct(YcdF en u base n(proj1 M)Hp N Alloc)as(Gu&Lu&Mem&Limit&Room).
set(next:=Yac base((n*n2w 16)+n2w 16)%w)in*.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(At:reached Yyu s p u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Alloc])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At Tail)as(i&last& [= <-] &_&Hit&Run& ->).
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
exists n,base,next,head,last;refine(conj Hit(conj Run(conj Read(conj eq_refl(conj _(conj _(conj _(conj _(conj Low(conj(Room Cap) (conj Limit _))))))))))).
- unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N.
- unfold head,en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dest.
- change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(Yn u next);unfold Yn;rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- split;[exact Mem|].
intro T;apply(YqT s head hdr hdr T(N.le_refl _));[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ _;change(memory u a=memory s a);rewrite Mem;reflexivity].
Qed.
Theorem YcdJ {F}(s t:state 64 F)hdr dst ret:mapped s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")dst ->evaluate(Yyu,s)=(Some(panSem.Return ret),t) ->exists n base next head last,reached Yyu s YcdG head/\evaluate(YcdG,head)=(Some(panSem.Return ret),last) /\ eval s(YjY(strlit "pl")56)=Some(ValWord n) /\Ya head(strlit "i")(n2w 0) /\Ya head(strlit "nwd")n/\Ya head(strlit "wr")dst/\ FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\Yn head next/\ w2n hdr<=w2n base/\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next/\w2n next<=w2n Yy/\ (YcO s hdr ->YcO head hdr).
Proof.
intros M Floor D E;destruct(YcdI s t hdr dst ret M Floor D E)as(n&base&next&head&last&Hit&Run&Read&I0&Count&W&Slots&Hp&Lo&Size&Cap&_&Tab).
exists n,base,next,head,last;repeat first[assumption|split].
Qed.
End QaSC.
Module QaSD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaS QcN QQ QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH QaA QaOh QgV.
Lemma YcdK {F}(s t:state 64 F)array count out dst hdr:mapped s ->YaJ(w2n hdr)(globals s) ->YcO s hdr ->eval s count=Some(ValWord(n2w 0)) ->eval s out=Some(ValWord dst) ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")[array;count;out],s)=(None,t) ->YcO t hdr.
Proof.
intros M(mark&Hp&Low&Fit)Tab N O Dlow Dfit E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,O in Args;destruct(eval s array);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Nz:Ya en(strlit "n")(n2w 0))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(D:Ya en(strlit "out")dst)by reflexivity.
destruct(YcWd en mid mark dst rv M Hp Fit Nz D Dfit Body)as(_&Globals&Older).
apply(YqT en mid hdr hdr Tab(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros;apply Older;lia].
Qed.
End QaSD.
Module QiR.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH QgV QaSC.
Definition YcdL:=match YcdH with While _ row=>row|_=>panLang.Skip end.
Definition YMQ:=match YOs with Seq _ p=>p|_=>panLang.Skip end.
End QiR.
Module QaSE.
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
Import QN QT QU Qbe QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiR QaO QaK QaZ.
Definition YcdM:=match YcdL with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YcdN {F}(s t:state 64 F)base i buf size:FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->FLOOKUP(locals s)(strlit "e")=Some(panSem.RStruct[ValWord buf;ValWord size]) ->evaluate(YcdM,s)=(None,t) ->let slot:=(base+i*n2w 16)%w in locals t=locals s|+ (strlit "i",ValWord(i+n2w 1)%w) /\ globals t=globals s/\ memory t slot=Word buf/\ memory t(slot+n2w 8)%w=Word size/\ forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base I Pair Run;cbn zeta.
destruct(Ya5 _ _ _ _ Run)as(u&A&Rest).
destruct(Ya5 _ _ _ _ Rest)as(v&B&Adv).
destruct(Ybr _ _ _ _ A)as(Lu&Gu).
destruct(Ybr _ _ _ _ B)as(Lv&Gv).
set(slot:=(base+i*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de ?val,s)=_=>assert(D:eval s de=Some(ValWord slot))by(cbn[eval OPT_MMAP];rewrite Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity);assert(V:eval s val=Some(ValWord buf))by(cbn[eval];rewrite Pair;reflexivity)end.
destruct(YbT _ _ _ _ _ _ D V A)as(_&Wa&Fa).
lazymatch type of B with evaluate(Store ?de ?val,u)=_=>assert(D':eval u de=Some(ValWord(slot+n2w 8)%w))by(cbn[eval OPT_MMAP];rewrite Lu,Gu,Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity);assert(V':eval u val=Some(ValWord size))by(cbn[eval];rewrite Lu,Pair;reflexivity)end.
destruct(YbT _ _ _ _ _ _ D' V' B)as(_&Wb&Fb).
assert(Ne:slot<>(slot+n2w 8)%w).
{ intro Eq;apply(f_equal(fun x=>(x-slot)%w))in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate. }
destruct(Yc5 _ _ _ _ Adv)as(val&Inc& ->).
cbn[eval OPT_MMAP]in Inc;rewrite Lv,Lu,I in Inc;injection Inc as<-.
split;[cbn[set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End QaSE.
Module QaSF.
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
Import QU QaM Qda QJ.
Local Opaque evaluate Yi.
Import QQ Qaj.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QbY Qbe Qr7 Q8l.
Local Opaque YkZ.
Import alignment.
Import Qbt Q8l QfV.
Theorem YcdO {F} (s t:state 64 F)payload tail ret:mapped s ->Ya s(strlit "payload")payload ->evaluate(DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"]tail,s)=(Some(panSem.Return ret),t) ->exists entry fin:state 64 F,evaluate(tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ globals t=globals fin/\ locals entry=locals s|+ (strlit "hl",ValWord(n2w(YkZ payload))) /\mapped entry/\ globals entry=globals s/\memory entry=memory s/\be entry=be s.
Proof.
intros Map Pay E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&rv&z&fin&A&L&Measure&Run& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Pay in A;injection A as<-;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn L)as(w& [= <-] &Arg& ->).
assert(Pure:@Y59 F(Yh guestFn_rlp_list_header_len)).
{ apply(YVf(arithmetic_function 4) (Yt3 4));vm_compute;reflexivity. }
pose proof(Pure(set_locals ls(dec_clock s))z _(proj1 Map)Measure)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl.
change(memory z=memory s)in Mem;change(globals z=globals s)in Gl.
pose proof(YbHZ(set_locals ls(dec_clock s))z payload rv(proj1 Map)Arg Measure)as ->.
pose proof(YI _ _ _ _ Measure Map)as Mz;pose proof(evaluate_invariants _ _ _ _ Measure)as(D&_&BE&_).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]]];auto.
Qed.
End QaSF.
Module QaSG.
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
Import QN QT QU QaB QQ Qbe Qgh Qaa Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfe QaY QaD1 Qeu Ql3 QaA Qix Qgh.
Definition finish_list_tail:=match Yh guestFn_rlp_finish_list with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Theorem YcdP {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "hl")(n2w 1) ->Ya s(strlit "payload")(n2w n) ->n<=48 ->w2n dst+64<dimword 64 ->evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)) /\globals t=globals s/\Yeh s t(w2n dst)64.
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaG copy _ _ _ _ eq_refl E)as(u&Copy&R).
destruct(YaG header _ _ _ _ eq_refl R)as(v&Header&End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w 1)%w))by(unfold finish_copy_dst;cbn[eval OPT_MMAP loc];rewrite D,H;reflexivity).
assert(Pos:w2n(dst+n2w 1)%w=w2n dst+1)by(apply Yq;lia).
destruct(Qix.copy_call_range s u finish_copy_dst finish_copy_source(loc "payload")_ n(proj1 M)A P ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as(Lu&W).
assert(Gu:globals u=globals s)by(exact(globals_check_sound _ YC2 copy eq_refl s u _(proj1 M)Copy)).
pose proof(YI _ _ _ _ Copy M)as Mu.
destruct(YbP _ _ _ _ _ Header Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Call&_& ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Lu,D,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(Ybgk entry z dst val(proj1 Mu)eq_refl ltac:(lia)Call)as(k&K&_&Gz&Z)end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(1+n)))).
{ cbn[eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(YmR _ _ _ _ _ Rv End)as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by(cbn[set_locals dec_clock]in*;lia);apply W;lia]].
Qed.
End QaSG.
Module QaSH.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSF QaSG Qa1 Q8l.
Theorem YcdQ {F}(s t:state 64 F)dst n ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_end")(dst+n2w(9+n))%w ->n<=48 ->w2n dst+64<dimword 64 ->evaluate(Yh guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)) /\globals t=globals s/\Yeh s t(w2n dst)64.
Proof.
intros M D P Bound Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&V&E& ->).
cbn[eval OPT_MMAP]in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v)in V.
rewrite<-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as<-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s)in E.
assert(Pay:Ya st(strlit "payload")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcdO st z(n2w n)finish_list_tail ret M Pay E)as(entry&fin&Tail&Mem&Gl&L&Me&Ge&We&_).
assert(W:YkZ(n2w n)=1).
{ unfold YkZ;cbn[asm.word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 55:word 64))with 55;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(55<? n)eqn:C;[apply N.ltb_lt in C;lia|reflexivity]. }
rewrite W in L.
assert(Ds:Ya entry(strlit "dst")dst)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:Ya entry(strlit "hl")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:Ya entry(strlit "payload")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(YcdP entry fin dst n ret Me Ds H Pn Bound Fit Tail)as(R&G&Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End QaSH.
Module QaSI.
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
Import QN QT QU QaB QQ Qbe Q1M Q1N Q58 Qgh QFS Qax Qsk Qaa Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YcdR:=match Yh guestFn_encode_withdrawal_rlp with|DecCall _ _ _ _(Dec _ _ _ rest) =>rest|_=>Skip end.
Definition YcdS:=match YcdR with|DecCall _ _ _[_;v]_=>v|_=>Const(n2w 0)end.
Theorem YcdT {F} (s t:state 64 F)buf ret:mapped s ->Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->w2n buf+180<dimword 64 ->evaluate(YcdR,s)=(Some(panSem.Return ret),t) ->exists u fin n,evaluate(YcVc,u)=(Some(panSem.Return ret),fin) /\ mapped u/\ Ya u(strlit "buf")buf/\ 24<=n<=48/\ Ya u(strlit "p")(buf+n2w(9+n))%w/\ globals u=globals s/\ Yeh s u(w2n buf+9)n/\ memory t=memory fin/\globals t=globals fin.
Proof.
intros M Buf P Fit E;set(p:=(buf+n2w 9)%w)in*.
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
change(evaluate(DecCall(strlit "w")One(strlit "rlp_encode_word")[loc "p";YcdS] (Seq cursor_advance YcVb),s)=(Some(panSem.Return ret),t))in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Tail& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s YcdS)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
destruct(YavY YcdS s v eq_refl V)as(w& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>destruct(YbEM entry z p w val(proj1 M)eq_refl eq_refl ltac:(lia)Call)as(k&K& -> &G&Mem)end.
destruct(YaG cursor_advance _ _ _ _ eq_refl Tail)as(next&Adv&Rest).
destruct(YbFE _ _ _ _ _ P Adv)as(Pn&Gn&Mn).
assert(Mnxt:mapped next)by(eapply YI;[exact Adv|exact(YI _ _ _ _ Call M)]).
assert(Bn:Ya next(strlit "buf")buf).
{ destruct(Yc5 _ _ _ _ Adv)as(v&A& ->).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(Pos':w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
destruct(YcVe next fin _ ret Mnxt Pn ltac:(lia)Rest)as(u&j&Finish&Mu&Bu&J&Pu&Gu&Wu).
exists u,fin,(k+j);split;[exact Finish|split;[exact Mu|split;[unfold Ya in*;rewrite Bu;exact Bn|split;[lia|split]]]].
- unfold p in Pu;rewrite<- !word_add_n2w,!WORD_ADD_ASSOC;exact Pu.
- split;[change(globals z=globals s)in G;congruence|split;[|split;reflexivity]].
intros a H;rewrite Wu by lia;rewrite Mn;apply Mem;lia.
Qed.
End QaSI.
Module QaSJ.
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
Import QN QQ Qax Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YcdU {F}(s t:state 64 F)key e tail n hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yac hp(n2w n)) /\w2n hp+n<=w2n(Yac hp(n2w n)) /\w2n(Yac hp(n2w n))<=w2n Yy/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w n))).
Proof.
intros M H Fit Small V E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body(conj eq_refl(conj eq_refl Gl))))).
Qed.
End QaSJ.
Module QaSK.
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
Import QN QT QU QQ Qbe Q58 Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSI Q58 QaSJ Qa1 Qad Qae.
Definition YcdV:=match Yh guestFn_encode_withdrawal_rlp with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem YcdW {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->exists u fin n,evaluate(YcVc,u)=(Some(panSem.Return ret),fin) /\ mapped u/\ Ya u(strlit "buf")hp/\ 24<=n<=48/\ Ya u(strlit "p")(hp+n2w(9+n))%w/\ Yn u(Yac hp(n2w 64)) /\ w2n hp+64<=w2n(Yac hp(n2w 64)) /\ w2n(Yac hp(n2w 64))<=w2n Yy/\ Yeh s u(w2n hp+9)n/\ memory t=memory fin/\globals t=globals fin/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 64))).
Proof.
intros M Hp Bound E.
destruct(YcdU s t(strlit "buf") (Const(n2w 64))YcdV 64 hp ret M Hp Bound ltac:(vm_compute;reflexivity)eq_refl E)as(b&out&Mb&Lb&Mem&Hb&Room&Limit&Body&Mt&Gt&Gb).
assert(Buf:Ya b(strlit "buf")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(Dec(strlit "p")One(Op asm.Add[loc "buf";Const(n2w 9)])YcdR,b)=(Some(panSem.Return ret),out))in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&z&V&Run& ->).
cbn[eval OPT_MMAP]in V;rewrite Buf in V;injection V as<-.
set(entry:=set_var _ _ b)in Run.
assert(Be:Ya entry(strlit "buf")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Pe:Ya entry(strlit "p")(hp+n2w 9)%w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcdT entry z hp ret Mb Be Pe ltac:(change(w2n Yy)with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia)Run)as(u&fin&n&End&Mu&Bu&Nn&Pu&Gu&Frame&Last&Scope).
exists u,fin,n;split;[exact End|split;[exact Mu|split;[exact Bu|split;[exact Nn|split;[exact Pu|split]]]]].
- unfold Yn;rewrite Gu;exact Hb.
- split;[exact Room|split;[exact Limit|split;[intros a H;rewrite Frame by exact H;exact(f_equal(fun m=>m a)Mem)|split;[exact(eq_trans Mt Last)|split;[exact(eq_trans Gt Scope)|exact(eq_trans Gu Gb)]]]]].
Qed.
End QaSK.
Module QaSL.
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
Import QN QT QQ Qbe Qax Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSH QaSK Qad Qae.
Theorem YcdX {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->exists size,25<=size<=49/\ret=panSem.RStruct[ValWord hp;ValWord(n2w size)] /\ w2n hp+64<=w2n(Yac hp(n2w 64)) /\w2n(Yac hp(n2w 64))<=w2n Yy/\ globals t=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 64))) /\ Yeh s t(w2n hp)64.
Proof.
intros M Hp Fit Run.
destruct(YcdW s t hp ret M Hp Fit Run)as(u&fin&n&End&Mu&Buf&Nn&P&Hu&Room&Limit&Frame&Mem&Gt&Gu).
destruct(Ybd _ _ _ _ _ _ _ _ End)as(vs&pc&ls&sh&value&z&last&Args&Look&Compact&Ret& ->).
change(OPT_MMAP(eval u)[loc "buf";loc "p"]=Some vs)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite Buf,P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Compact with evaluate(_,?entry)=_=>destruct(YcdQ entry z hp n value Mu eq_refl eq_refl ltac:(lia)ltac:(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Compact)as(-> &G&Out)end.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval OPT_MMAP set_var set_locals locals]in Ret;rewrite !FLOOKUP_UPDATE in Ret;cbn in Ret;rewrite Buf in Ret;injection Ret as<- <-.
exists(1+n);split;[lia|split;[reflexivity|split;[exact Room|split;[exact Limit|split;[exact(eq_trans Gt(eq_trans G Gu))|]]]]].
intros a Outside;rewrite Mem;change(memory z a=memory s a);rewrite Out by exact Outside;apply Frame;lia.
Qed.
End QaSL.
Module QaSM.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiR QaSE QaSL Qae Qad Qak QaC.
Theorem YcdY {F}(s t:state 64 F)hp base i:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")i ->evaluate(YcdL,s)=(None,t) ->let slot:=(base+i*n2w 16)%w in let next:=Yac hp(n2w 64)in exists size,25<=size<=49/\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\ w2n hp+64<=w2n next/\w2n next<=w2n Yy/\Ya t(strlit "i")(i+n2w 1)%w/\ memory t slot=Word hp/\memory t(slot+n2w 8)%w=Word(n2w size) /\ forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr I E;cbn zeta.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&u&Args&Look&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(Yh guestFn_encode_withdrawal_rlp,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YcdX en z hp val M H Cap Call)as(size&B& -> &Room&Limit&G&W)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Gr:FLOOKUP(globals entry)(strlit "wd_rlp_slices")=Some(ValWord base))by(change(FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Ir:Ya entry(strlit "i")i)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
destruct(YcdN entry u base i hp(n2w size)Gr Ir eq_refl Body)as(Lu&Gu&Wa&Wb&Keep).
exists size;split;[exact B|split;[exact(eq_trans Gu G)|split;[exact Room|split;[exact Limit|split]]]].
- apply YcJ;[discriminate|unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity].
- split;[exact Wa|split;[exact Wb|intros a Low X Y;exact(eq_trans(Keep a X Y)(W a(or_introl Low)))]].
Qed.
End QaSM.
Module QaSN.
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
Import QN QT QU QQ Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiR Qae Qad.
Import QaSM.
Definition YcdZ(base:word 64)(i:N):=(base+n2w(i*16))%w.
Definition Ycda {F}(s:state 64 F)(base:word 64)(n filled top:N):=forall k,k<filled ->exists buf size,w2n base+n*16<=w2n buf/\ w2n buf+64<=top/\ 25<=size<=49/\ memory s(YcdZ base k)=Word buf/\memory s(YcdZ base k+n2w 8)%w=Word(n2w size).
Lemma Ycdb(base:word 64)n k:k<n ->w2n base+n*16<dimword 64 ->w2n(YcdZ base k)=w2n base+k*16/\w2n(YcdZ base k+n2w 8)%w=w2n base+k*16+8.
Proof.
intros K Fit;assert(P:w2n(YcdZ base k)=w2n base+k*16)by(apply Yq;lia).
split;[exact P|rewrite Yq by lia;lia].
Qed.
Theorem Ycdc {F}(s t:state 64 F)hp base j n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+n*16<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->j<n ->Ycda s base n j(w2n hp) ->evaluate(YcdL,s)=(None,t) ->let next:=Yac hp(n2w 64)in Ycda t base n(j+1)(w2n next) /\globals t=globals s|+ (strlit "heap_ptr",ValWord next) /\ w2n hp+64<=w2n next/\w2n next<=w2n Yy/\Ya t(strlit "i")(n2w(j+1)) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M H Cap Room Ar I Lt Prior Run;cbn zeta.
destruct(YcdY s t hp base(n2w j)M H Cap Ar I Run)as(size&B&G&Grow&Limit&It&Wa&Wb&Keep).
rewrite word_add_n2w in It;rewrite word_mul_n2w in Wa,Wb,Keep.
fold(YcdZ base j)in Wa,Wb,Keep.
assert(Fit:w2n base+n*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycdb base n j Lt Fit)as(P&Q).
split.
- intros k K;destruct(N.eq_dec k j)as[->|Diff].
+exists hp,size;auto.
+assert(Kj:k<j)by lia;destruct(Prior k Kj)as(buf&len&Lo&Hi&Width&A&D).
destruct(Ycdb base n k ltac:(lia)Fit)as(X&Y).
exists buf,len;split;[exact Lo|split;[lia|split;[exact Width|]]].
split;[rewrite Keep;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|rewrite Keep;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[exact G|split;[exact Grow|split;[exact Limit|split;[exact It|]]]].
intros a Low;apply Keep;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End QaSN.
Module QaSO.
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
Import QN QT QU QQ Qbe Qaa QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaOK QaOJ QaOH QaSN Qad Qae.
Definition Ycdd {F}(s:state 64 F)(base:word 64)(filled top:N):=forall k,k<filled ->exists buf size,w2n base+80<=w2n buf/\ 1<=w2n size/\w2n buf+w2n size<=top/\ memory s(YcdZ base k)=Word buf/\memory s(YcdZ base k+n2w 8)%w=Word size.
Theorem Ycde {F}(s t:state 64 F)base hp n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->n<5 ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+80<=w2n hp ->Ycdd s base n(w2n hp) ->evaluate(YcVm,s)=(None,t) ->exists next count,n<=count<=n+1/\Ya t(strlit "n")(n2w count) /\Ycdd t base count(w2n next) /\ Yn t next/\w2n hp<=w2n next<=w2n Yy/\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M Arr Nn Count H Cap Room Prefix Run.
destruct(YcVx s t base(n2w n)M Arr Nn Run)as(b&v&Mb&Mem&G&Ab&Nb&If&Mt&Gt&Transfer).
destruct(YrC _ _ _ _ If)as[(w&_&_&Blob)| ->].
2:{ exists hp,n;split;[lia|split;[exact(Transfer _ Nb)|split;[unfold Ycdd;rewrite Mt,Mem;exact Prefix|]]].
split;[unfold Yn;rewrite Gt,G;exact H|split;[lia|rewrite Gt,G,Mt,Mem;auto]]. }
assert(Hb:Yn b hp)by(unfold Yn;rewrite G;exact H).
destruct(YcVu b v hp base(n2w n)Mb Hb Cap Ab Nb Blob)as(len&next&Size&Limit&Gv&Nv&Wa&Wb&Keep).
rewrite word_add_n2w in Nv;rewrite word_mul_n2w in Wa,Wb,Keep;fold(YcdZ base n)in Wa,Wb,Keep.
assert(Fit:w2n base+5*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycdb base 5 n Count Fit)as(P&Q).
exists next,(n+1);split;[lia|split;[exact(Transfer _ Nv)|split]].
- intros k K;rewrite Mt;destruct(N.eq_dec k n)as[->|Diff].
+exists hp,(len+n2w 1)%w;assert(S:w2n(len+n2w 1)%w=w2n len+1)by(apply Yq;change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split;[lia|split;[lia|auto]]].
+destruct(Prefix k ltac:(lia))as(ptr&sz&Lo&One&End&A&D).
destruct(Ycdb base 5 k ltac:(lia)Fit)as(X&Y).
exists ptr,sz;split;[exact Lo|split;[exact One|split;[lia|]]].
split;[rewrite Keep,Mem;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|rewrite Keep,Mem;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[unfold Yn;rewrite Gt,Gv,FLOOKUP_UPDATE;reflexivity|split;[lia|split]].
+intros key K;rewrite Gt,Gv,FLOOKUP_UPDATE,G;destruct(decide _);congruence||reflexivity.
+intros a L;rewrite Mt,Keep,Mem;[reflexivity|lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End QaSO.
Module QaSP.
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
Import QN QT QU Qbe Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qxe QaQ QaHu Ql3 Qdb.
Definition Ycdf:list N:=[0;8;16;24;32;40;48;56].
Definition Ycdg(block:bool):=Yh(if block then guestFn_sha256_block else guestFn_sha256_state_init).
Example sha_state_checked block:YbDF(strlit "stp")Ycdf(Ycdg block)=true/\ Ql3.globals_check no_reads(Ycdg block)=true.
Proof. destruct block;vm_compute;auto. Qed.
Example sha_be32_checked:byte_output_check(strlit "p")4(Yh guestFn_st_be32)=true/\ Ql3.globals_check no_reads(Yh guestFn_st_be32)=true.
Proof. vm_compute;auto. Qed.
Lemma Ycdh {F} block(s t:state 64 F)ptr ret:code s=Yi ->Ya s(strlit "stp")ptr ->w2n ptr+64<=dimword 64 ->evaluate(Ycdg block,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yeh s t(w2n ptr)64.
Proof.
intros C P Fit E;destruct(sha_state_checked block)as(W&G).
split;[exact(Ql3.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t _ C E)|].
intros a Sep;assert(Avoid:forall i,In i Ycdf ->a<>(ptr+n2w i)%w).
{ intros off Inside Eq;assert(B:off<=56)by(unfold Ycdf in Inside;cbn in Inside;intuition lia).
subst a;rewrite Yq in Sep by lia;lia. }
exact(proj2(YbDM _ _ _ W s t _ ptr a P Avoid(or_intror(ex_intro _ _ eq_refl))E)).
Qed.
Lemma Ycdi {F}(s t:state 64 F)ptr r:code s=Yi ->Ya s(strlit "p")ptr ->w2n ptr+4<=dimword 64 ->evaluate(Yh guestFn_st_be32,s)=(r,t) ->globals t=globals s/\Yeh s t(w2n ptr)4.
Proof.
intros C P Fit E;destruct sha_be32_checked as(W&G);split.
- exact(Ql3.globals_check_sound no_reads(fun f(H:no_reads f=true)=>False_rect _ ltac:(discriminate))_ G s t r C E).
- intros a Sep;exact(proj1(Yc4O _ _ _ W s t ptr r a P Fit Sep E)).
Qed.
End QaSP.
Module QaSQ.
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
Import QN QT QU Qbe Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSP QoT QKW QaY QaA QaZ Qd0.
Definition Ycdj:exp 64:=Cmp asm.NotLower(loc "len")(increment(strlit "i")(n2w 64)).
Definition Ycdk:=While Ycdj YZt.
Lemma Ycdl {F}(s t:state 64 F)src ptr:code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->evaluate(discard "sha256_block"[Var Global(strlit "sha_st");src],s)=(None,t) ->globals t=globals s/\Yeh s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite P in Args;destruct(eval s src)as[w|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_block")=Some([(strlit "stp",One);(strlit "blk",One)],(Yh guestFn_sha256_block,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Ycdh true en z ptr val C eq_refl Fit B)end.
Qed.
Lemma Ycdm {F}(s:state 64 F)n i:Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->eval s Ycdj=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;unfold Ycdj;cbn[eval loc];rewrite(Ybj _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem Ycdn {F}(s t:state 64 F)ptr n i:code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->Ya s(strlit "len")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->evaluate(Ycdk,s)=(None,t) ->exists j,Ya t(strlit "i")(n2w j) /\j<=n/\n-j<64/\globals t=globals s/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\Yeh s t(w2n ptr)64.
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C P Fit N I Le Bound E;unfold Ycdk in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ycdm s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as<-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[reflexivity|split;[auto|intros a _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YZt,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfU YZt eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya5 _ _ _ _ Row)as(v&Call&Inc).
destruct(Ycdl(dec_clock s)v YHL ptr C P Fit Call)as(G&W).
pose proof(Yil _ _ _ _ Call)as L.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(Yc5 _ _ _ _ Inc)as(x&Add& ->);rewrite(Ybj _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence||reflexivity).
assert(Iz:Ya next(strlit "i")(n2w(i+64)))by reflexivity.
assert(Pz:FLOOKUP(globals next)(strlit "sha_st")=Some(ValWord ptr))by(change(FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord ptr));rewrite G;exact P).
destruct(IH(n-(i+64))ltac:(lia)next(i+64)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)Pz Fit ltac:(unfold Ya;rewrite Names by discriminate;exact N)Iz More Bound E)as(j&J&B&R&Gt&Keys&Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact(eq_trans Gt G)|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Sep;exact(eq_trans(Wt a Sep)(W a Sep)).
Qed.
End QaSQ.
Module QaSR.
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
Import QN QT QU Qbe Qgh Qaa Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSP QaY QaA QhC QaZ Qd0 Qa1.
Definition Ycdo:=match Yh guestFn_sha256_finish with Dec _ _ _(Seq p _)=>p|_=>Skip end.
Definition Ycdp:=match Ycdo with While _ p=>p|_=>Skip end.
Lemma Ycdq {F}(s t:state 64 F)dest value ptr:code s=Yi ->eval s dest=Some(ValWord ptr) ->w2n ptr+4<=dimword 64 ->evaluate(discard "st_be32"[dest;value],s)=(None,t) ->locals t=locals s/\globals t=globals s/\Yeh s t(w2n ptr)4.
Proof.
intros C D Fit Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[dest;value]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value)as[w|]in Args;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be32,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
split;[reflexivity|];lazymatch type of B with evaluate(_,?en)=_=>exact(Ycdi en z ptr _ C eq_refl Fit B)end.
Qed.
Lemma Ycdr {F}(s t:state 64 F)out j:code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "i")(n2w j) ->j<=8 ->w2n out+32<=dimword 64 ->evaluate(Ycdo,s)=(None,t) ->globals t=globals s/\Yeh s t(w2n out)32.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j C Out I J Fit Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 8)):exp 64).
change(evaluate(While g Ycdp,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run;destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Lt:j<8)by(destruct(N.eq_dec j 8)as[->|Ne];[unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate On|lia]).
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ycdp,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfU Ycdp eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ya5 _ _ _ _ Step)as(u&Call&Inc).
pose proof(Yvy(dec_clock s)(strlit "out")(strlit "i")out(n2w j)4 Out I)as D.
unfold Yg1 in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(out+n2w(j*4))%w=w2n out+j*4)by(apply Yq;lia).
lazymatch type of Call with evaluate(panLang.Call _ _[?de;?val],_)=_=>destruct(Ycdq(dec_clock s)u de val(out+n2w(j*4))%w C D ltac:(lia)Call)as(L&Gu&Frame)end.
destruct(Yc5 _ _ _ _ Inc)as(v&Add& ->);cbn[eval OPT_MMAP]in Add;rewrite L,I in Add;injection Add as<-.
set(next:=set_var _ _ u)in*.
assert(Iz:Ya next(strlit "i")(n2w(j+1)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0),word_add_n2w;reflexivity).
assert(Oz:Ya next(strlit "out")out)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Out).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock next<=clock s-1)in Spent.
destruct(IH(clock next)ltac:(lia)next eq_refl(j+1) (eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Oz Iz ltac:(lia)Fit Run)as(Gt&W).
split;[exact(eq_trans Gt Gu)|intros a Sep;rewrite W by exact Sep;apply Frame;lia].
Qed.
Theorem Ycds {F}(s t:state 64 F)out ret:code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_sha256_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yeh s t(w2n out)32.
Proof.
intros C Out Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin& [= <-] &Run& ->).
set(head:=set_var _ _ s)in Run.
destruct(QaA.YdO Ycdo _ head fin ret(fun x y v X=>YfU Ycdo eq_refl x y _ X)Run)as(u&Loop&End).
assert(O:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
destruct(YmR u fin(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exact(Ycdr head u out 0 C O eq_refl ltac:(lia)Fit Loop).
Qed.
End QaSR.
Module QC4.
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
Import QN QT QU QaB Qbe Qgh Qaa Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSR QaSQ Qhm Qg0 QaY QaA.
Definition Ycdt k:exp 64:=Var Global(strlit k).
Definition Ycdu:exp 64:=Op asm.Sub[Op asm.Add[Ycdt "sha_pad";loc "total"];Const(n2w 8)].
Definition Ycdv:exp 64:=panLang.Shift ast.Lsl(loc "len")(Const(n2w 3)).
Definition Ycdw src:=discard "sha256_block"[Ycdt "sha_st";src].
Definition Ycdx:=If(Cmp asm.Equal(loc "total")(Const(n2w 128))) (Ycdw(Op asm.Add[Ycdt "sha_pad";Const(n2w 64)]))Skip.
Definition Ycdy:=discard "sha256_finish"[Ycdt "sha_st";loc "out"].
Definition Ycdz:=Seq(discard "st_be64"[Ycdu;Ycdv]) (Seq(Ycdw(Ycdt "sha_pad"))(Seq Ycdx(Seq Ycdy(panLang.Return(Const(n2w 0)))))).
Definition outside_bytes(a p:word 64)n:=w2n a+8<=w2n p \/w2n p+n<=w2n a.
Definition Yce0 a st pad out:=outside_bytes a st 64/\outside_bytes a pad 128/\outside_bytes a out 32.
Definition YMC {F}(s:state 64 F)(st pad:word 64):=FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord pad).
Lemma Yce1 {F}(s t:state 64 F)out:code s=Yi ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Ycdy,s)=(None,t) ->globals t=globals s/\Yeh s t(w2n out)32.
Proof.
intros C O Fit E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[Ycdt "sha_st";loc "out"]=Some vs)in Args;cbn[OPT_MMAP eval loc Ycdt]in Args;rewrite O in Args;destruct(FLOOKUP(globals s)(strlit "sha_st"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "sha256_finish")=Some([(strlit "stp",One);(strlit "out",One)],(Yh guestFn_sha256_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Ycds en z out val C eq_refl Fit B)end.
Qed.
Lemma Yce2 {F}(s t:state 64 F)st pad out total ret:code s=Yi ->YMC s st pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")out -> (total=64 \/total=128) ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ycdz,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,Yce0 a st pad out ->memory t a=memory s a.
Proof.
intros C(St&Pad)Tot O Size StFit PadFit OutFit Run.
assert(D:eval s Ycdu=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ycdu;cbn[eval OPT_MMAP loc Ycdt];rewrite Pad,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yq;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(Yaf2 _ _ _ _ _ _ _ ret _(w2n pad)128 Yahd C D(fun en last rv Ce Arg E=>st_be64_writes en last _ rv(w2n pad)128 Ce Arg ltac:(lia)ltac:(lia)ltac:(lia)E)Run)as(u&Lu&Cu& (Gu&Wu) &Rest).
destruct(YaG(Ycdw(Ycdt "sha_pad"))_ u t ret eq_refl Rest)as(v&First&More).
destruct(Ycdl u v _ st Cu ltac:(rewrite Gu;exact St)StFit First)as(Gv&Wv).
destruct(YaG Ycdx _ v t ret eq_refl More)as(z&Second&Tail).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
assert(Sv:FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord st))by(rewrite Gv,Gu;exact St).
assert(SecondFrame:locals z=locals v/\globals z=globals v/\Yeh v z(w2n st)64).
{ destruct(YrC _ _ _ _ Second)as[(w&_&_&Call)| ->];[split;[exact(Yil _ _ _ _ Call)|exact(Ycdl _ _ _ st Cv Sv StFit Call)]|split;[reflexivity|split;[reflexivity|intros a _;reflexivity]]]. }
destruct SecondFrame as(Lz&Gz&Wz).
destruct(YaG Ycdy _ z t ret eq_refl Tail)as(q&Finish&End).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,(Yil _ _ _ _ First),Lu;exact O).
destruct(Yce1 z q out(eq_trans(evaluate_code_invariant _ _ _ _ Second)Cv)Oz OutFit Finish)as(Gq&Wq).
destruct(YmR q t(Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(globals q=globals s);congruence|intros a(A&B&Fout);change(memory q a=memory s a);rewrite Wq,Wz,Wv,Wu;assumption||reflexivity].
Qed.
End QC4.
Module QaSS.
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
Import QN QT QU QaB QQ Qbe Qaa Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QC4 QaY Qfe Qeu Ql3 Qre Qep Qa1.
Definition Yce3:=Ycdt "sha_pad".
Definition Yce4:=If(Cmp asm.NotLower(loc "rem")(Const(n2w 56))) (Assign Local(strlit "total")(Const(n2w 128)))Skip.
Definition Yce5:exp 64:=Op asm.Add[Yce3;loc "rem"].
Definition Yce6:=Seq(discard "memzero"[Yce3;Const(n2w 128)]) (Seq(discard "memcpy"[Yce3;Op asm.Add[loc "p";loc "i"];loc "rem"]) (Seq(StoreByte Yce5(Const(n2w 128))) (Dec(strlit "total")One(Const(n2w 64))(Seq Yce4 Ycdz)))).
Theorem Yce7 {F}(s t:state 64 F)st pad out n ret:mapped s ->YMC s st pad ->Ya s(strlit "rem")(n2w n) ->n<64 ->Ya s(strlit "out")out ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yce6,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,Yce0 a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)Rem Small O StFit PadFit OutFit E.
destruct(YaG(discard "memzero" _)_ s t ret eq_refl E)as(u&Zero&R).
destruct(YRw s u Yce3(Const(n2w 128))pad 128(proj1 M)Pad eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu&Gu&Wu).
set(copy:=discard "memcpy"[Yce3;Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaG copy _ u t ret eq_refl R)as(v&Copy&R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact(proj1 M)).
assert(Pu:eval u Yce3=Some(ValWord pad))by(change(FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad));rewrite Gu;exact Pad).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w n)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w n)));rewrite Lu;exact Rem).
pose proof(Qfe.copy_call_range u v Yce3(Op asm.Add[loc "p";loc "i"])(loc "rem")pad n Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(Gv:globals v=globals u)by(exact(Ql3.globals_check_sound _ YC2 copy eq_refl u v _ Cu Copy)).
pose proof(Yil _ _ _ _ Copy)as Lv.
destruct(Yb9Y _ _ _ _ _ _ R2)as(z&Tag&R3).
assert(TagAddr:eval v Yce5=Some(ValWord(pad+n2w n)%w)).
{ unfold Yce5;cbn[eval OPT_MMAP Yce3 Ycdt loc];rewrite Gv,Gu,Lv,Lu,Pad,Rem;change(Some(ValWord(pad+(n2w n+n2w 0))%w)=Some(ValWord(pad+n2w n)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w n)%w=w2n pad+n)by(apply Yq;lia).
destruct(YG3 Yce5(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz&Gz&Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value&fin& [= <-] &R4& ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaG Yce4 Ycdz head fin ret eq_refl R4)as(q&Test&End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z/\memory q=memory z/\Ya q(strlit "out")out).
{ destruct(YrC _ _ _ _ Test)as[(w&_&_&A)| ->].
- destruct(Yc5 _ _ _ _ A)as(x& [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total&Sz&Tq&Gq&Mq&Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Sq:YMC q st pad)by(unfold YMC;rewrite Gq,Gz,Gv,Gu;auto).
destruct(Yce2 q fin st pad out total ret Cq Sq Tq Oq Sz StFit PadFit OutFit End)as(Gf&Wf).
split;[change(globals fin=globals s);congruence|intros a Sep;change(memory fin a=memory s a);rewrite Wf by exact Sep;rewrite Mq].
destruct Sep as(_&PadSep&_);unfold outside_bytes in PadSep;rewrite Wz,Wv,Wu;lia||reflexivity.
Qed.
End QaSS.
Module QaST.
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
Import QN QT QU QaB QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSP QaSQ QC4 QaSS QoT QaY QaA Qa1 Qd0 QaQ.
Definition Yce8:=discard "sha256_state_init"[Ycdt "sha_st"].
Lemma Yce9 {F}(s t:state 64 F)ptr:code s=Yi ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->evaluate(Yce8,s)=(None,t) ->globals t=globals s/\Yeh s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
change(OPT_MMAP(eval s)[Ycdt "sha_st"]=Some vs)in Args;cbn[OPT_MMAP eval Ycdt]in Args;rewrite P in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sha256_state_init")=Some([(strlit "stp",One)],(Yh guestFn_sha256_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(Ycdh false en z ptr val C eq_refl Fit B)end.
Qed.
Theorem YceA {F}(s t:state 64 F)st pad out n ret:mapped s ->YMC s st pad ->Ya s(strlit "out")out ->Ya s(strlit "len")(n2w n) ->n+64<dimword 64 ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_sha256,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,Yce0 a st pad out ->memory t a=memory s a.
Proof.
intros M(St&Pad)O Len Small StFit PadFit OutFit E.
destruct(YaG Yce8 _ s t ret eq_refl E)as(u&Init&Rest).
destruct(Yce9 s u st(proj1 M)St StFit Init)as(Gu&Wu);pose proof(Yil _ _ _ _ Init)as Lu.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(QaA.YdO Ycdk _ head fin ret(fun x y v X=>YfU Ycdk eq_refl x y _ X)Phase)as(z&Blocks&After).
assert(Mh:mapped head)by(exact(YI _ _ _ _ Init M)).
assert(LenH:Ya head(strlit "len")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Len).
assert(StH:FLOOKUP(globals head)(strlit "sha_st")=Some(ValWord st))by(change(FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st));rewrite Gu;exact St).
destruct(Ycdn head z st n 0(proj1 Mh)StH StFit LenH eq_refl ltac:(lia)Small Blocks)as(j&Iz&Le&R&Gz&Keys&Wz).
assert(Nz:Ya z(strlit "len")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact LenH).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value&last&V&Body& ->).
cbn[eval OPT_MMAP]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;rewrite<-n2w_sub in V by lia;injection V as<-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Gb:YMC b st pad)by(unfold YMC;change(globals b)with(globals z);rewrite Gz;change(globals head)with(globals u);rewrite Gu;auto).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact O).
destruct(Yce7 b last st pad out(n-j)ret(YI _ _ _ _ Blocks Mh)Gb eq_refl R Ob StFit PadFit OutFit Body)as(Gf&Wf).
split;[exact(eq_trans Gf(eq_trans Gz Gu))|intros a Sep;change(memory last a=memory s a);rewrite Wf by exact Sep].
change(memory z a=memory s a);rewrite Wz by exact(proj1 Sep);exact(Wu a(proj1 Sep)).
Qed.
End QaST.
Module QDf.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag QcB Qmo Qad QQ QT QaM QaB Qak QaA QmQ Qgh QaQ Qbe.
Local Opaque evaluate Yi.
Import QC4 Qan.
Lemma YceB {F} (s t:state 64 F)hp:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(YnI,s)=(None,t) ->YMC t hp(Yac hp(n2w 64)).
Proof.
intros C Hp Hi E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
assert(Fn:FLOOKUP Yi(strlit "sha256_init")=Some([],(Yh guestFn_sha256_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e)in*end.
destruct(YaG(Ymm(strlit "sha_st")64)_ entry z rv eq_refl B)as(a&A&E1).
destruct(YaG(Ymm(strlit "sha_pad")128)_ a z rv eq_refl E1)as(b&P&End).
destruct(Ytu entry a _ 64 hp C Hp Hi eq_refl A)as(_&Hi1&_&G).
set(next:=Yac hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next))by(rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(Ytu a b _ 128 next(eq_trans(evaluate_code_invariant _ _ _ _ A)C)Ha Hi1 eq_refl P)as(_&_&_&G2).
destruct(YmR b z(panLang.Const(n2w 0))(n2w 0)rv eq_refl End)as(-> & ->).
unfold YMC;cbn[set_locals empty_locals globals];rewrite G2,G,!FLOOKUP_UPDATE;split;reflexivity.
Qed.
Definition YceC(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "sha256_init")).
Definition YceD:=Seq Yn3 YGs.
Example sha_runtime_checks:List.forallb(entry_ok(strlit "sha_st")YceC)(functions guestAst)=true/\ List.forallb(entry_ok(strlit "sha_pad")YceC)(functions guestAst)=true/\ keeps_key(strlit "sha_st")YceC YceD=true/\keeps_key(strlit "sha_pad")YceC YceD=true.
Proof. vm_compute;auto. Qed.
Definition YSj:word 64:=n2w sourceBase.
Definition YUX:=Yac YSj(n2w 64).
Example sha_buffers_before_sponge:w2n YSj+64<=w2n YG/\w2n YUX+128<=w2n YG.
Proof. vm_compute;split;discriminate. Qed.
Theorem YceE {F}(s a b:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(YgO,s)=(None,a) ->evaluate(YnI,a)=(None,b) ->forall p u,reached YceD b p u ->YMC u YSj YUX.
Proof.
intros M Base Mem Sha p u Path;pose proof(YI _ _ _ _ Mem M)as Ma;pose proof(YI _ _ _ _ Sha Ma)as Mb.
pose proof(YbLO s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
destruct(YceB a b YSj(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as(St&Pad).
destruct sha_runtime_checks as(A&B&C&D).
unfold YMC;rewrite(proj2(Yaf _ _ A YceD b p u(proj1 Mb)C Path)),(proj2(Yaf _ _ B YceD b p u(proj1 Mb)D Path));auto.
Qed.
End QDf.
Module QaSU.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaST QC4 QDf Qan QaY QaA.
Import Parameters.
Definition YceF(floor:word 64)(a:word 64):=w2n YG<=w2n a/\w2n a+8<=w2n floor.
Lemma YceG {F}(s t:state 64 F)src len dest out floor:mapped s ->YMC s YSj YUX -> (forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->globals t=globals s/\forall a,YceF floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M S Len D Fit E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
cbn[OPT_MMAP]in Args;destruct(eval s src)as[p|]in Args;[|discriminate Args];destruct(eval s len)as[v|]eqn:V in Args;[|discriminate Args];rewrite D in Args;injection Args as<-.
destruct(Len v V)as(n& -> &Bound).
assert(Fn:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YceA en z YSj YUX out n val M S eq_refl eq_refl Bound ltac:(vm_compute;discriminate)ltac:(vm_compute;reflexivity)Fit Run)as(G&Frame)end.
split;[exact G|intros a(Above&Before)Apart;apply Frame;unfold Yce0,outside_bytes;destruct sha_buffers_before_sponge as(A&B);repeat split;[right;lia|right;lia|exact Apart]].
Qed.
Lemma YceH {F}(s t:state 64 F)src len dest out floor:mapped s ->YMC s YSj YUX -> (forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->globals t=globals s/\forall a,YceF floor a ->memory t a=memory s a.
Proof.
intros M S Len D Low Fit E;destruct(YceG s t src len dest out floor M S Len D Fit E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YceF in R;lia]].
Qed.
End QaSU.
Module QaSV.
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
Import QN QT QU QQ Qbe Qaa Qda QbC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSO QaSN QaSU QC4 QDf QZ Qdd QhC QaZ Qad.
Definition request_hash_loop:=match Yh guestFn_compute_requests_hash with|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq p _)))=>p|_=>Skip end.
Definition YceI:=match request_hash_loop with While _ row=>row|_=>Skip end.
Definition YceJ:exp 64:=Op asm.Add[loc "arr";Panop Mul[loc "i";Const(n2w 16)];Const(n2w 8)].
Theorem YceK {F}(s t:state 64 F)base cat n j:mapped s ->YMC s YSj YUX ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "i")(n2w j) ->j<n<=5 ->w2n cat+n*32+8<=w2n Yy ->Ycdd s base n(w2n cat) ->evaluate(YceI,s)=(None,t) ->globals t=globals s/\(forall a,YceF cat a ->memory t a=memory s a).
Proof.
intros M SG A C I(Lt&Small)Fit Prefix E.
destruct(Ya5 _ _ _ _ E)as(u&Run&Inc).
destruct(Prefix j Lt)as(buf&len&Lo&Nonempty&Bound&_&Ln).
assert(LAddr:eval s YceJ=Some(ValWord(YcdZ base j+n2w 8)%w)).
{ unfold YceJ;cbn[eval OPT_MMAP loc];rewrite A,I.
change(Some(ValWord(base+(n2w j*n2w 16+n2w 8))%w)=Some(ValWord(YcdZ base j+n2w 8)%w));unfold YcdZ;rewrite WORD_ADD_ASSOC,word_mul_n2w;reflexivity. }
assert(Len:forall v,eval s(panLang.Load One YceJ)=Some v ->exists l,v=ValWord(n2w l) /\l+64<dimword 64).
{ intros v V;destruct(YgT s _ v V)as(w& ->);pose proof(YlY _ _ _ _ LAddr V)as Eq;rewrite Ln in Eq;injection Eq as<-.
exists(w2n len);rewrite n2w_w2n;split;[reflexivity|change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia]. }
pose proof(Yvy s(strlit "cat")(strlit "i")cat(n2w j)32 C I)as D;unfold Yg1 in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(cat+n2w(j*32))%w=w2n cat+j*32)by(apply Yq;change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(panLang.Call _ _[?src;?le;?de],_)=_=>destruct(YceH s u src le de(cat+n2w(j*32))%w cat M SG Len D ltac:(lia)ltac:(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(G&W)end.
destruct(Yc5 _ _ _ _ Inc)as(v&V& ->);split;[exact G|exact W].
Qed.
End QaSV.
Module QgL.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaZ QaIw.
Import alignment.
Import Parameters SourceSemantics.
Import QaQ QAr Qvp Qsr.
Definition Yni(h ptr len:word64):=w2n len<=heapEnd/\ ((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YG<=w2n(byte_align ptr) /\w2n(byte_align ptr)+8<=w2n h).
Definition YU3(k:trie_block_kind):option N:=match k with leaf_block=>Some 48|branch_block=>Some 160|_=>None end.
Definition YceL kinds(live:word64->Prop) (a:word64):=exists n off,live n/\YU3(kinds n)=Some off/\ (a=(n+n2w off)%w \/a=(n+n2w(off+8))%w).
Definition YTG(h:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=YceL kinds live;holds:=fun m=>forall n off,live n ->YU3(kinds n)=Some off ->ordinaryDomain(n+n2w off)%w/\ordinaryDomain(n+n2w(off+8))%w/\Yni h(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A&B&V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma YceM {F}(s:state 64 F)h hp live kinds n:mapped s ->YjO(w2n hp)live kinds ->w2n h<=w2n hp ->holds(Ylx kinds live)(memory s) ->holds(YTG h kinds live)(memory s) ->live n ->kinds n=leaf_block ->YbIi s hp n.
Proof.
intros M(Room&_)Before Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[Yc6]in Room.
destruct(Graph n In)as(Tag&_);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w/\ordinaryDomain(n+n2w 56)%w/\Yni h(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd&Ld&Bound&First);change(w2n len<=heapEnd)in Bound.
destruct(YbKm s ptr len)as(f&Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[intro Pos;exact(N.le_trans _ _ _(proj2(proj2(First Pos)))Before)|exact Bound]]]]]]].
Qed.
End QgL.
Module QiT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QaS QcN QQ QbX QaY QaT Qah Qac.
Import SourceSemantics.
Import QTP QaB.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH Qdi QaA Qai Qak QaOj QaOh QaS9 QiG QaSA Qh7 QgV.
Theorem YceN input ctxt s0 k pre last hdr dst wd ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->YaJ(w2n hdr)(globals pre) ->YcO pre hdr ->Ya pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n Yy ->Ya pre(strlit "wr")wd ->lower<=clock last ->exists b,reached indexed_transactions pre Yyu b/\evaluate(Yyu,b)=(Some(panSem.Return ret),last) /\ Ya b(strlit "wr")wd/\YaJ(w2n hdr)(globals b) /\ (eval pre(YjY(strlit "pl")40)=Some(ValWord(n2w 0)) ->YcO b hdr) /\ (YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->YcWf start h hdr en) ->YcO b hdr).
Proof.
intros D start At Run Floor Table Dest Low Fit W EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
rewrite index_transactions_call in Run.
destruct(YaG(Call(Some(None,None))(strlit "build_mpt_indexed")YcVY)Yyu pre last ret eq_refl Run)as(b&Call&Tail).
assert(Next:reached indexed_transactions pre Yyu b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:Ya b(strlit "wr")wd)by(unfold Ya;rewrite(Yil _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(Ycd4 pre b YcVY(w2n hdr)C Floor Call)|]]]].
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[YjY(strlit "pl")32;YjY(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
destruct(eval pre(YjY(strlit "pl")32))as[arr|]eqn:Array;[|discriminate Args];destruct(eval pre(YjY(strlit "pl")40))as[count|]eqn:Count;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- intros Zero;injection Zero as Z;subst count.
assert(N:Ya entry(strlit "n")(n2w 0))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Floor as(mark&Heap&Before&Limit).
destruct(YcWd entry mid mark dst rv(path_mapped _ _ _ _ M Enter)Heap Limit N O ltac:(pose proof(w2n_lt Yy);lia)Body)as(_&Globals&Older).
apply(YqT entry mid hdr hdr Table(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ Bound;apply Older;lia].
- intros Prior Saved Fill;exact(Ycd5 input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved Fill Floor Table O Low ltac:(pose proof(w2n_lt Yy);lia)Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End QiT.
Module Qja.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qlc Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qaq Qav Qae Qad.
Import alignment.
Import QaS Qqp Qfd.
Import QiG QaO3 QaM QhZ Qep Qac QhI Qi8 QiJ.
Definition YceO(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "wr" /\ f=strlit "alloc")|_=>false end.
Definition YceP:=match prefix_target YceO[]byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition withdrawal_root_allocation:=DecCall(strlit "wr")One(strlit "alloc")[panLang.Const(n2w 32)]YceP.
Example withdrawal_root_steps:prefix_target YceO[]byte_tail=Some withdrawal_root_allocation/\ prefix_target Ycd8[strlit "wr"]YceP=Some indexed_transactions/\ forallb(YaD YceO writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YceQ {F}(s t:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->exists pre last dst,reached YgG s indexed_transactions pre/\ evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\Ya pre(strlit "wr")dst/\ w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M H Cap Run;destruct withdrawal_root_steps as(A&B&Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _(reached_root _ _)Run)as(first&lastb&Rb&_&Byte).
destruct(Yb9Y _ _ _ _ _ _ Byte)as(c&Put&More).
assert(Rc:reached YgG s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry&z&At&_&Body).
assert(Floor:YaJ(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_&Marks&Pure&No);destruct permanent_sponge_checks as(C&_).
refine(Yom YgG s(w2n hdr) (proj1 M)_ YceO Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(YaR _ _ C _ _ _ _(proj1 M)No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst&Ptr&Low&Fit).
destruct(YcUr s entry z YgG(strlit "wr")YceP 32 dst ret(path_mapped _ _ _ _ M At)Ptr Fit ltac:(vm_compute;reflexivity)At Body)as(bound&fin&Site&Mb&L&_&_&Room&Limit&Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre&last&Next&Slots&End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold Ya;rewrite(Slots _(or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YceR {F}(s t pre:state 64 F)hdr ret:mapped s ->Yn s hdr ->w2n hdr<=w2n Yy ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->reached YgG s indexed_transactions pre ->exists dst,Ya pre(strlit "wr")dst/\w2n hdr<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
intros M Hp Cap E Site.
destruct(YceQ s t hdr ret M Hp Cap E)as(p&last&dst&At&Tail&Facts).
assert(U:p=pre)by(eapply(YcdA Ycd8 YcdB(proj1 header_trie_single_site)YgG s p pre indexed_transactions(proj2 header_trie_single_site)(proj1 M)eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qja.
Module Qjd.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qep QJ QaM QQ QY QhR Qbe QcB QTP QaO1 QaO3 Qae Qad QaO4 QaO5 QaO6 QcN Qan Qa6 Qdf Qag Qac.
Example header_keeps_block_key:keeps_key(strlit "bs")YdE YgG=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YceS {F}(s t:state 64 F)ret hp st pad:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YcO s hp ->Yb5 s st pad YG ->evaluate(YgG,s)=(Some(panSem.Return ret),t) ->exists pre last,reached YgG s YRR pre/\evaluate(YRR,pre)=(Some(panSem.Return ret),last) /\ Ya pre(strlit "h")hp/\YcO pre hp/\(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
Proof.
intros M Hp Upper Table(St&Pad&Bounds)Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs&tab&_&_&_&_&Bound&_);lia).
change(evaluate(Dec(strlit "pl")One(YjY(strlit "si")0)YcUy,s)=(Some(panSem.Return ret),t))in Run.
destruct(YDA _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&t1&Read&_&R1&E1).
destruct(YDA _ _ _ _ _ _ _ _ _ R1 E1)as(raw&t2&_&_&R2&E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YcUr s entry t2 _(strlit "h")YcUl 248 hp ret M Hp Upper eq_refl R2 E2)as(b&lastb&Rb&Mb&Lb&Memb&Gb&First&Cap1&Eb).
set(oh:=Yac hp(n2w 248))in*.
assert(Hb:Ya b(strlit "h")hp)by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64)by(pose proof(w2n_lt oh);lia).
destruct(YcUv F b lastb ret hp Mb Hb Lo Fit Eb)as(c&lastc&Rc&Mc&Lc&Gc&Memc&Ec).
assert(Hc:Yn c oh)by(unfold Yn;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]YcUz,c)=(Some(panSem.Return ret),lastc))in Ec.
destruct(YcUr b c lastc _(strlit "oh")YcUz 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)as(d&lastd&Rd&Md&Ld&Memd&Gd&Second&Cap2&Ed).
set(tmp:=Yac oh(n2w 32))in*.
assert(Hd:Yn d tmp)by(unfold Yn;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(YcUr b d lastd _(strlit "tmp") (Seq Yb9U byte_tail)8 tmp ret Md Hd Cap2 eq_refl Rd Ed)as(e&laste&Re&Me&Le&Meme&Ge&Third&Cap3&Ee).
assert(He:Ya e(strlit "h")hp)by(unfold Ya;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:Ya e(strlit "oh")oh)by(unfold Ya;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:Ya e(strlit "tmp")tmp)by(unfold Ya;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:Yb5 e st pad YG)by(unfold Yb5;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(YcUw e laste ret hp tmp oh st pad YG Me He Te Oe Ke Fit ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt tmp);lia)Ee)as(pre&last&At&Pay&H&Mem).
assert(Visit:reached YgG s YRR pre)by(eapply reached_trans;[exact Rb|];eapply reached_trans;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
assert(W:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
{ intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity. }
split;[|exact W];apply(YqT s pre hp hp Table(N.le_refl _)).
- exact(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ pre(proj1 M)header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- exact W.
Qed.
End Qjd.
Module Qi3.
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
Import QN QT QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QJ QaM QQ QY QhR Qbe Qad QaS QcN Qa6 Qdf Qag Qac.
Import Qda.
Import asm.
Import QaO7 QaOC Qic QbX Qak QcZ.
Local Opaque guestAst Yi evaluate.
Definition indexed_transactions:=match YcV7 with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard(Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:YcV7=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F)size ret:Ya s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->w2n size<=8388608/\reached(Seq reject_size indexed_transactions)s indexed_transactions s/\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _)s)in E;cbn[evaluate_body]in E;rewrite G in E.
change(match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s)with|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn(Raise _ _)s)in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_&&_)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _)s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem YceT {F}(s t:state 64 F)hp ret:mapped s ->Ya s(strlit "h")hp ->w2n hp<=w2n Yy ->YcO s hp ->YaJ(w2n hp)(globals s) ->evaluate(YRR,s)=(Some(panSem.Return ret),t) ->exists u fin size,reached YRR s indexed_transactions u/\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\ Ya u(strlit "bl")size/\w2n size<=8388608/\YaJ(w2n hp)(globals u) /\YcO u hp/\(forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
Proof.
intros M H Hi R Credit E.
destruct(YcVE F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia)Credit E)as(en&end_&Site&Body&Hh& (base&Hp&Floor&Fit) &Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")YdE YRR=true)by(vm_compute;reflexivity).
assert(Re:YcO en hp).
{ apply(YqT s en hp hp R(N.le_refl _));[exact(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(YMU _ _ _ _ _ _ _ _ _ _ Site Body)as(vs&p&ls&rt&v&mid&last&Args&L&In&Call&Post&Tail&Exit).
assert(Fn:FLOOKUP Yi(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yh guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(YfI v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YcVU st mid base _ Me Hp Fit Call)as(Ptr&Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(K:Ya u(strlit "bl")size)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap&Step&Run).
exists u,last,size;split;[exact(reached_trans _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
split;[|intros a B;change(memory mid a=memory s a);rewrite(Same a ltac:(lia));exact(Keep a B)].
apply(YqT en u hp hp Re(N.le_refl _)).
- rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ u(proj1 M)Key Post)),(proj2(Yaf _ _(proj1 block_pointer_after_init)_ s _ en(proj1 M)Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End Qi3.
Module QWQ.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdd QaIw QaN QaM QJ.
Definition YceU(key:mlstring)(p:prog 64):=match p with|Call(Some(Some(Global,_),None))_ _=>true|_=>framed key p end.
Lemma YceV {F} k p(s t:state 64 F):YceU k p=true ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try solve[intros Q E;exact(Ybg k _ Q _ _ _ E Logic.I)].
destruct o as[[[[scope key]|]handler]|];try destruct scope;try destruct handler;try solve[intros Q E;exact(Ybg k _ Q _ _ _ E Logic.I)].
intros _ E;rewrite(YavD _ _ _ _ _ E);reflexivity.
Qed.
Fixpoint spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=if mark p then true else match p with|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&spine_slot mark key b|Seq a b=>YceU key a&&spine_slot mark key b|_=>false end.
Lemma Yzk {F} mark target(u:state 64 F)p s key:caller_path mark target u p s ->spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply YceV;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End QWQ.
Module QaSW.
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
Import QN QT Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIw QaM QJ QWQ Qep.
Definition YceW(key:mlstring)(p:prog 64):=match p with StoreByte _ _=>true|_=>YceU key p end.
Lemma YceX {F} k p(s t:state 64 F):YceW k p=true ->evaluate(p,s)=(None,t) ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try exact(YceV _ _ s t);intros _ E;rewrite(Yb9Z _ _ _ _ E);reflexivity.
Qed.
Fixpoint byte_spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=if mark p then true else match p with|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&byte_spine_slot mark key b|Seq a b=>YceW key a&&byte_spine_slot mark key b|_=>false end.
Lemma YceY {F} mark target(u:state 64 F)p s key:caller_path mark target u p s ->byte_spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[byte_spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep&Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply YceX;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End QaSW.
Module QaSX.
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
Import QN QT QQ Qbe Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIw Qae Qaj QxR.
Lemma YceZ {F}(s t:state 64 F)tail hp ret:mapped s ->Yn s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(strlit "mark",ValWord hp) /\Yx b=Yx s/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\globals t=globals fin.
Proof.
intros M H E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YI _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yn in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|split;reflexivity].
Qed.
End QaSX.
Module QaSY.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSO QaSN QaSU QC4 QDf Qan Qad QaSV QaIw Qd0 QaN.
Theorem Ycea {F}(s t:state 64 F)base cat n j:mapped s ->YMC s YSj YUX ->Ya s(strlit "arr")base ->Ya s(strlit "cat")cat ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n cat ->w2n cat+n*32+8<=w2n Yy ->Ycdd s base n(w2n cat) ->evaluate(request_hash_loop,s)=(None,t) ->globals t=globals s/\forall a,YceF cat a ->memory t a=memory s a.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s ->j M SG Arr Cat Nn I(Le&Small)Low Before Fit Prefix Run.
change(evaluate(While(Yc8f "n")YceI,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Yc8f "n"))as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;split;[reflexivity|intros a _;reflexivity]].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(Yc8l s "n" j n w Le ltac:(change(2^32)with 4294967296;lia)I Nn Guard Nz)as Less.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YceI,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfU YceI eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YceK(dec_clock s)z base cat n j M SG Arr Cat I ltac:(lia)Fit Prefix Step)as(G&W).
assert(SGz:YMC z YSj YUX)by(unfold YMC;rewrite G;exact SG).
assert(Nz':Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite(Ybg(strlit "n")YceI eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Az:Ya z(strlit "arr")base)by(unfold Ya;rewrite(Ybg(strlit "arr")YceI eq_refl _ _ _ Step Logic.I);exact Arr).
assert(Cz:Ya z(strlit "cat")cat)by(unfold Ya;rewrite(Ybg(strlit "cat")YceI eq_refl _ _ _ Step Logic.I);exact Cat).
pose proof(YqD(strlit "i")YceI 1 eq_refl(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
assert(Pz:Ycdd z base n(w2n cat)).
{ intros k K;destruct(Prefix k K)as(buf&size&Lo&One&B&A&D).
assert(Safe:w2n base+n*16<dimword 64)by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycdb base n k K Safe)as(P&Q).
exists buf,size;split;[exact Lo|split;[exact One|split;[exact B|]]].
split;rewrite W by(unfold YceF;lia);assumption. }
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl(j+1)(YI _ _ _ _ Step M)SGz Az Cz Nz' Iz ltac:(lia)Low Before Fit Pz Run)as(Gt&Wt).
split;[exact(eq_trans Gt G)|intros a Region;exact(eq_trans(Wt a Region)(W a Region))].
Qed.
End QaSY.
Module QaSZ.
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
Import QN QT QU QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSU QC4 QDf QaY QaIw Qd0 QaN QpL QaA.
Definition Yceb:exp 64:=Panop Mul[loc "n";Const(n2w 32)].
Definition concat_finish:prog 64:=Seq(discard "sha256"[loc "cat";Yceb;loc "out"]) (Seq(discard "heap_release"[loc "mark"])(panLang.Return(Const(n2w 0)))).
Lemma Ycec {F}(s:state 64 F)n:Ya s(strlit "n")(n2w n) ->eval s Yceb=Some(ValWord(n2w(n*32))).
Proof. intro H;unfold Yceb;cbn[loc eval OPT_MMAP];rewrite H;change(Some(@ValWord 64(n2w n*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Theorem Yced {F}(s t:state 64 F)mark n out floor ret:mapped s ->YMC s YSj YUX ->n<=5 ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "mark")mark ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->globals t=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,YceF floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG Small Nn Mk Dst Fit E;unfold concat_finish in E.
Ltac take_call E u Call Tail:=lazymatch type of E with evaluate(Seq ?p _,_)=_=>destruct(YdO p _ _ _ _(fun x y v X=>YfU p eq_refl x y _ X)E)as(u&Call&Tail)end.
take_call E u Sha Tail;take_call Tail z Release End.
assert(Len:forall v,eval s Yceb=Some v ->exists k,v=ValWord(n2w k) /\k+64<dimword 64).
{ intros v H;rewrite(Ycec s n Nn)in H;injection H as<-;exists(n*32);split;[reflexivity|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YceG s u(loc "cat")Yceb(loc "out")out floor M SG Len Dst Fit Sha)as(G&Frame).
assert(Mu:Ya u(strlit "mark")mark)by(unfold Ya;rewrite(Ybg(strlit "mark")(discard "sha256"[loc "cat";Yceb;loc "out"])eq_refl _ _ _ Sha Logic.I);exact Mk).
destruct(YbVx u z mark(proj1(YI _ _ _ _ Sha M))Mu Release)as(_&Mem&Gl).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(globals z=globals s|+(strlit "heap_ptr",ValWord mark) /\forall a,YceF floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory z a=memory s a);rewrite Gl,G,Mem;auto.
Qed.
End QaSZ.
Module QaSa.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSO QaSU QC4 QDf Qan Qad QaSV QaIw Qd0 QaN QaSX QaSJ QaSY QaSZ Qae Qa1 Qaj QaA Qbg.
Definition Ycee:exp 64:=Op asm.Add[Yceb;Const(n2w 8)].
Definition Ycef:prog 64:=Dec(strlit "i")One(Const(n2w 0))(Seq request_hash_loop concat_finish).
Theorem Yceg {F}(s t:state 64 F)base hp n out floor ret:mapped s ->YMC s YSj YUX ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n out+32<=dimword 64 ->Ycdd s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YceF floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E.
change(evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall(strlit "cat")One(strlit "alloc")[Ycee]Ycef),s)=(Some(panSem.Return ret),t))in E.
destruct(YceZ _ _ _ _ _ M H E)as(b&fin&Mb&Lb&Data&Alloc&Mt&Gt).
unfold Yx in Data;injection Data as MemB Gb.
Ltac Yceh name L:=unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[|];first[reflexivity|assumption|congruence|exfalso;congruence].
assert(Nb:Ya b(strlit "n")(n2w n))by(Yceh "n" Lb).
assert(Sz:eval b Ycee=Some(ValWord(n2w(n*32+8)))).
{ unfold Ycee;cbn[eval OPT_MMAP];rewrite(Ycec b n Nb);change(Some(@ValWord 64(n2w(n*32)+n2w 8)%w)=Some(ValWord(n2w(n*32+8))));rewrite word_add_n2w;reflexivity. }
assert(Hb:Yn b hp)by(unfold Yn;rewrite Gb;exact H).
destruct(YcdU b fin(strlit "cat")Ycee Ycef(n*32+8)hp ret Mb Hb Cap ltac:(change(dimword 64)with 18446744073709551616;lia)Sz Alloc)as(c&last&Mc&Lc&MemC&Hc&Room&Limit&Phase&Mf&Gf&Gc).
destruct(returned_decl _ _ _ _ _ _ _ Phase)as(x&endst&V&Run& ->);injection V as<-.
set(head:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
destruct(YdO request_hash_loop concat_finish head endst ret(fun a z v X=>YfU request_hash_loop eq_refl a z _ X)Run)as(u&Loop&Finish).
Ltac local_c lc lb:=unfold Ya in*;rewrite lc,FLOOKUP_UPDATE;destruct(decide _);[congruence|];rewrite lb,FLOOKUP_UPDATE;destruct(decide _);congruence.
assert(Ac:Ya c(strlit "arr")base)by(local_c Lc Lb).
assert(Nc:Ya c(strlit "n")(n2w n))by(local_c Lc Lb).
assert(Oc:Ya c(strlit "out")out)by(local_c Lc Lb).
assert(Kc:Ya c(strlit "mark")hp)by(local_c Lc Lb).
assert(Cc:Ya c(strlit "cat")hp)by(Yceh "cat" Lc).
assert(SGc:YMC head YSj YUX).
{ change(YMC c YSj YUX);unfold YMC;rewrite Gc,Gb;destruct SG as(S1&S2);split;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pc:Ycdd head base n(w2n hp))by(change(Ycdd c base n(w2n hp));unfold Ycdd;rewrite MemC,MemB;exact Prefix).
Ltac YbMG:=apply Yat;[discriminate|assumption].
destruct(Ycea head u base hp n 0 Mc SGc ltac:(YbMG)ltac:(YbMG)ltac:(YbMG)ltac:(apply YaS)ltac:(lia)Low Before ltac:(lia)Pc Loop)as(Gu&Wu).
assert(SGu:YMC u YSj YUX)by(unfold YMC;rewrite Gu;exact SGc).
Ltac YaPU key loopE:=unfold Ya;rewrite(Ybg(strlit key)request_hash_loop eq_refl _ _ _ loopE Logic.I);apply Yat;[discriminate|assumption].
destruct(Yced u endst hp n out floor ret(YI _ _ _ _ Loop Mc)SGu Small ltac:(YaPU "n" Loop)ltac:(YaPU "mark" Loop)ltac:(YaPU "out" Loop)Fit Finish)as(Ge&We).
change(globals fin=globals endst)in Gf;change(memory fin=memory endst)in Mf.
change(globals u=globals c)in Gu.
split.
- rewrite Gt,Gf,Ge,Gu,Gc,Gb,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;symmetry;exact H|reflexivity].
- intros a Reg Apart;rewrite Mt,Mf,We by assumption;rewrite Wu by(unfold YceF in*;lia);change(memory c a=memory s a);rewrite MemC,MemB;reflexivity.
Qed.
Theorem Ycei {F}(s t:state 64 F)base hp n out floor ret:mapped s ->YMC s YSj YUX ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "arr")base ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=5 ->w2n YG<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->Ycdd s base n(w2n hp) ->evaluate(Yh guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,YceF floor a ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Dlow Fit Prefix E;destruct(Yceg s t base hp n out floor ret M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E)as(G&W).
split;[exact G|intros a R;apply W;[exact R|left;unfold YceF in R;lia]].
Qed.
End QaSa.
Module QaSb.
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
Import QN QT QU QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaSO QC4 QDf Qan QaY Qad QaIw.
Import list.
Import QaSa QcN Qae QaA.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].
Theorem Ycej {F}(s t:state 64 F)base hp n dst hdr:mapped s ->YMC s YSj YUX ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->Ya s(strlit "rh")dst ->n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->Ycdd s base n(w2n hp) ->YcO s hdr ->evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s/\YcO t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Table E.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Before:w2n YG<=w2n base)by(destruct Table as(bs&tab&_&_&A&B&C&_);lia).
Ltac param st:=unfold st,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(Ycei entry z base hp n dst hdr rv M SG H Cap ltac:(param entry)ltac:(param entry)ltac:(param entry)Small Before Room ltac:(lia)Floor Fit Prefix Run)as(G&W).
split;[exact G|apply(YqT entry z hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a A B;apply W;split;assumption]].
Qed.
End QaSb.
Module QaSc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe QaZ Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Import Qmh Qu8.
Local Opaque Yi.
Import ProtectedGlobal.
Import Qsw.
Theorem Ycek {F}(s t:state 64 F)fr node hp:code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n hp<=w2n fr ->w2n fr+48<=dimword 64 ->evaluate(YbHF,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Fr Node Hp Fit Low End Run.
destruct(Ya5 _ _ _ _ Run)as(x&A&R1).
destruct(Ya5 _ _ _ _ R1)as(y&B&R2).
destruct(Ya5 _ _ _ _ R2)as(u&D&Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx&Gx&Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly&Gy&My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu&Gu&Mu).
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&z&Args&Look&Exec&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as<-.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,YbGA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(FE:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(YbGD entry z hp fr ret Cu HE Fit FE Exec)as Rest.
intros a Small.
assert(Sep:forall off,off<=40 ->a<>(fr+n2w off)%w)by(intros off Bound Eq;subst a;rewrite Yq in Small by lia;lia).
change(memory z a=memory s a);rewrite Rest by(first[left;exact Small|apply Sep;lia]).
change(memory u a=memory s a);rewrite Mu,My,Mx;repeat destruct(decide _);first[reflexivity|exfalso;apply(Sep 0 ltac:(lia));congruence|exfalso;apply(Sep 8 ltac:(lia));congruence|exfalso;apply(Sep 16 ltac:(lia));congruence].
Qed.
End QaSc.
Module QaSd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import QjB QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qam Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qo6.
Import Qsw.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qar Qp0 QaDX QaS QQ QJ QaSc QB3 QsV QBE Qd0 QaB Qgh.
Definition fill_encoding_loop:=match YC5 with Seq p _=>p|_=>panLang.Skip end.
Theorem Ycel {F}(s t:state 64 F)fr node hp ret:code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->evaluate(YbHO,s)=(Some(panSem.Return ret),t) ->exists entry post,reached YbHO s fill_encoding_loop entry/\evaluate(fill_encoding_loop,entry)=(None,post) /\YkH entry fr[fr] /\ memory entry(fr+n2w 8)%w=Word node/\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post/\(mapped s ->YZ s ->YZ entry/\YaJ(w2n hp)(globals entry)).
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
destruct(Yc4 _ _ _ _ _ _ Run)as(x&A&R1).
destruct(Yc4 _ _ _ _ _ _ R1)as(y&B&R2).
destruct(Yc4 _ _ _ _ _ _ R2)as(u&D&R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_=>destruct(YdO p _ _ _ _(fun a b v R=>Ys8 p eq_refl a b(Some(panSem.Return v))R)R3)as(z&Call&Rest)end.
assert(Setup:evaluate(YbHF,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(YbHG _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup)as(Stack&Child&LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached YbHO s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v&last&Read&_&Hit&Body& ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as<-.
set(head:=set_var YbB(ValWord fr)z)in*.
change(evaluate(Seq fill_encoding_loop(Seq(Y6p(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as ->_;pose proof(YfU fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(YaG(Y6p(strlit "scratch_release")(Var Local(strlit "mark")))_ post last ret eq_refl Body)as(fin&Release&End).
assert(Cp:code post=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(Yb5q _ _ _ post fin scratch_release_decl Cp Release)as(mark&_&_&Mem&_).
destruct(YmR fin last(panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exists head,post;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Child|split;[|split;[exact Mem|]]]]]].
- exact(Ycek s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia)ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia)Setup).
- intros Map Arena;split;[exact(YbHL s z None Map Arena Setup Logic.I)|].
destruct(Ybir YbHF s z hp None(proj2 walk_arenas_checked)Map Hp Fit Setup Logic.I)as(next&Ptr&Limits);exists next;exact(conj Ptr Limits).
Qed.
End QaSd.
Module QaSe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QkU QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qo6.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QsV QaS QQ QY QaSd Qar QLW Qae.
Theorem Ycem {F}(origin:prog 64)(start s t:state 64 F)node hp ret:mapped s ->YZ s ->Yn s hp ->Ya s(strlit "node")node ->reached origin start(Yh guestFn__node_rlp_fill)s ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->exists fr head post,reached origin start fill_encoding_loop head/\evaluate(fill_encoding_loop,head)=(None,post) /\ YkH head fr[fr] /\memory head(fr+n2w 8)%w=Word node/\ (forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post/\YZ head/\YaJ(w2n hp)(globals head).
Proof.
intros M Arena;pose proof(proj1 M)as C;pose proof Arena as(orig&fp&sp& (Hp&Fp&Sp) &_&Fit&Low&Order&High&_);intros H Node At E.
unfold Yn in H;rewrite H in Hp;injection Hp as<-.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ At E)as(vs&p&ls&sh&rv&u&fin& [= <-] &L&_&Mark&_&Site&Tail& ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&pc&locals0&rt&v&z&fin' & [= <-] &Look&_&Alloc&_&Init&Run& ->).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,YAx in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:YZ z)by(exact(YaBg st z(n2w 48)v Arena C eq_refl Alloc))end.
apply(YzG(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0&low&Gp&Gf&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as<-.
set(q:=Yp9(n2w 48)sp)in*;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q/\Ya entry(strlit "node")node).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
destruct(Ycel entry fin' q node hp ret(eq_trans Cz C)(proj1 Q)(proj2 Q)S H0 Fit ltac:(lia)ltac:(lia)Run)as(head&post&Hit&Walk&Packed&Child&Older&Exit&Layout).
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
exists q,head,post;split;[exact(reached_trans _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaSe.
Module QaSf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT Qqu QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QbC.
Import asm.
Import Qap Qbe QaZ Qa7 Qaa QgM.
Import Parameters.
Local Opaque Yi.
Import Qu8.
Local Opaque Yi.
Import ProtectedGlobal Qo6 Qa4.
Import QuD Qa8M Qa7t Qar.
Import QRm QJ Qan Qa8P QaQ.
Definition Ycen floor(a:word 64):=w2n YG<=w2n a/\w2n a+8<=floor.
Theorem Yceo {F} (s u t:state 64 F)hp fp sp q rest(floor:N):floor<=w2n hp ->code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->YkH s sp(q::rest) ->Ya s(strlit "child")(n2w 0) ->evaluate(YrN,s)=(None,u) -> (reached(If Yb77 YL8 YW7)u YW7 u ->evaluate(YW7,u)=(None,t) ->forall mid,evaluate(Yzx,u)=(None,mid) ->forall p,In p(q::rest) \/Ycen floor p ->memory mid p=memory u p) ->evaluate(If Yb77 YL8 YW7,u)=(None,t) ->exists next after,YkH t next after/\YbGJ sp next(q::rest)after/\forall a,Ycen floor a ->memory t a=memory s a.
Proof.
intros Floor C(Hp&Fp&Sp) (_&Fit&Low&Order&High&_)Stack Init Scan Protect Choice.
pose proof(YbId s u sp q rest C Stack Scan)as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan)C)as Cu.
assert(ScanMem:forall a,w2n a+8<=floor ->memory u a=memory s a).
{ destruct Stack as(_&Lsp&Top&Links).
destruct Links as(Base&Nz&Link&Tail).
pose proof(YbGF _ _ _ Tail)as Room.
assert(FitQ:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
intros a Small;apply(YbHC s u q a C Top);[intro Eq;subst a;rewrite Yq in Small by lia;change(2952790016<=w2n sp)in Lsp;change(w2n hp<=2952790016)in Fit;lia|exact Scan]. }
destruct(YbN4 _ _ _ _ _ _ _(reached_root _ _)Choice)as[(_&Push)|(Hit&Pop)].
- destruct(YbGB s u YrN _ _ eq_refl Init Scan)as(node&Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(YbU _ _(YbM _ 4)YrN(scan_preserves_pointer key K)s u None C Scan). }
destruct Packed as(Su&_&Top&Links).
destruct(YbGO u t sp fp hp node(q::rest)Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)ltac:(unfold scratchStart in Low;lia)Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low Push)as(new&Above&Drop&_&New&_&Writes).
exists new,(new::q::rest);split;[exact New|split;[left;exists new;auto|intros a[_ Small];rewrite Writes by(left;lia);exact(ScanMem a Small)]].
- specialize(Protect Hit Pop);exists sp,rest;destruct(YbIX u t sp q rest Cu Packed ltac:(intros mid Done a In;apply(Protect mid Done a);left;exact In)Pop)as(StackT&Move).
split;[exact StackT|split;[exact Move|]].
destruct(Ya5 _ _ _ _ Pop)as(mid&Done&Step);destruct(Yc5 _ _ _ _ Step)as(v&_& ->).
intros a Small;change(memory mid a=memory s a);rewrite(Protect mid Done a(or_intror Small));apply ScanMem;exact(proj2 Small).
Qed.
End QaSf.
Module QaSg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QT QaC Qms Qqu QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qap Qbe QaZ Qms Qdd Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qo6.
Import Qa8P Qa8M Qar Qa8Q QaSf QaS.
Definition Ycep {F} root(start:state 64 F)floor:=forall u sp q rest,reached root start YZE u ->YkH u sp(q::rest) ->forall popped,reached YZE u YW7 u ->evaluate(YW7,u)=(None,popped) ->forall mid,evaluate(Yzx,u)=(None,mid) ->forall p,In p(q::rest) \/Ycen floor p ->memory mid p=memory u p.
Theorem Yceq {F} root(start s t:state 64 F)sp q rest floor:reached root start YhW s ->code s=Yi ->YZ s ->YkH s sp(q::rest) ->YaJ floor(globals s) ->Ycep root start floor ->evaluate(YhW,s)=(None,t) ->exists next after,YkH t next after/\YbGJ sp next(q::rest)after/\forall a,Ycen floor a ->memory t a=memory s a.
Proof.
intros Here C(hp&fp&ptr& (Hp&Fp&Sp) &Ordered)Packed(heap&Gp&Lower&Cap)Protect Run;rewrite Hp in Gp;injection Gp as<-.
destruct Packed as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(Yd3 _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
destruct(YgT _ _ _ Read)as(node& ->).
destruct(Yd3 _ _ _ _ _ _ A)as(kind&b&Tag&B& ->).
destruct(YgT _ _ _ Tag)as(k& ->).
destruct(Yd3 _ _ _ _ _ _ B)as(child&c& [= <-] &D& ->).
destruct(Yd3 _ _ _ _ _ _ D)as(found&last& [= <-] &E& ->).
destruct(Ya5 _ _ _ _ E)as(mid&Scan&Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(K:Ya entry YbB q/\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbB,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YkH entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
assert(Site:reached root start YZE mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ Here(dec_run(strlit "nd")One _ p s _ Read eq_refl))as H1 end.
lazymatch type of B with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H1(dec_run(strlit "k")One _ p _ _ Tag eq_refl))as H2 end.
lazymatch type of D with evaluate(?p,_) =_=>pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))p _(ValWord(n2w 0))eq_refl eq_refl))as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(YbId entry mid sp q rest C Initial Scan)as Mid.
destruct(Yceo entry mid last hp fp sp q rest floor Lower C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid last)Choice)as(next&after&Final&Move&Older).
exists next,after;split;[repeat(apply YbIg;[discriminate|]);exact Final|exact(conj Move Older)].
Qed.
End QaSg.
Module QaSh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import Qc6 QQ QT Qms QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgX.
Import asm.
Import Qap Qbe Qms Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal Qo6.
Import Qar QaSf QaSg QaSd Qp0 QaDX Qd0 Qc6 QaS.
Import panProps.
Theorem Ycer {F} root(start s t:state 64 F)floor sp frames:reached root start fill_encoding_loop s ->mapped s ->YZ s ->YaJ floor(globals s) ->YkH s sp frames ->Ycep root start floor ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,Ycen floor a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames Same At M Arena Floor Packed Finish E.
change(evaluate(While(Cmp asm.NotEqual(Var Local YbB)(panLang.Const(n2w 0)))YhW,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as<-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached root start YhW(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption]).
destruct(evaluate(YhW,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfU YhW eq_refl _ _ _ Run)as Bad;destruct r;contradiction||discriminate E. }
destruct frames as[|q rest].
{ destruct Packed as(_&_&Top&_);cbn[eval]in G;rewrite Top in G;injection G as<-;contradiction Nz;reflexivity. }
destruct(Yceq root start(dec_clock s)u sp q rest floor Row(proj1 M)Arena Packed Floor Finish Run)as(next&after&Live&Move&Old).
assert(U:mapped u)by(exact(YI _(dec_clock s)_ _ Run M)).
assert(Au:YZ u)by(exact(YbHK(dec_clock s)u None M Arena Run Logic.I)).
assert(Fu:YaJ floor(globals u))by(exact(Yqo _(Yts floor)_(Ybiq floor)YhW(proj1 walk_arenas_checked)(dec_clock s)u None M Floor Run Logic.I)).
assert(Next:reached root start fill_encoding_loop u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|exact Nz|exact Tick|exact Run|left;reflexivity]]).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
intros a Bound;rewrite(IH(clock u)Short u t next after eq_refl Next U Au Fu Live Finish E a Bound);apply Old;exact Bound.
Qed.
End QaSh.
Module QaSi.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR Qbq QgM.
Import QaX QAT QaS QcN QQ QbX QaT.
Import SourceSemantics.
Import Qc6 Qbq.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH QaOf.
Import QaDX Qp0 Qlc Qc6 ProtectedGlobal Qa4.
Definition Yces f:=walk_helpers f||bool_decide(f=strlit "scratch_mark" \/f=strlit "scratch_release").
Lemma Ycet:arena_check Yces(Yh guestFn__node_rlp_fill)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yceu {F} low:@YtF(YaJ low)F Yces.
Proof.
intros f Checked;unfold Yces in Checked;apply Bool.orb_true_iff in Checked;destruct Checked as[Walk|Scratch];[exact(Ybiq low f Walk)|].
apply bool_decide_spec in Scratch;destruct Scratch as[->| ->];intros vs pc ls rt L s t value M(hp&Hp&B)Run;exists hp;split;[|exact B| |exact B].
- assert(Fn:FLOOKUP Yi(strlit "scratch_mark")=Some([],(Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbU _ _(YbM(strlit "heap_ptr")1)(Yh guestFn_scratch_mark)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
- assert(Fn:FLOOKUP Yi(strlit "scratch_release")=Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
rewrite(YbU _ _(YbM(strlit "heap_ptr")1)(Yh guestFn_scratch_release)eq_refl(set_locals ls s)t _(proj1 M)Run);exact Hp.
Qed.
Theorem Ycev {F}(s t:state 64 F)hdr ret:mapped s ->YcWZ s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->YcO t hdr ->YcWZ t hdr.
Proof.
intros M(hp&Hp&Low&Fit& (St&Pad&A&P&H&H2) &T)E Tab.
assert(Floor:YaJ(w2n hdr)(globals s))by(exists hp;auto).
destruct(Yqo _(Yts _)_(Yceu _)_ Ycet s t _ M Floor E Logic.I)as(next&Next&L&Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|split;[|exact Tab]]]].
split;[|split;[|auto]].
- rewrite(YbU _ _(YbM(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact St.
- rewrite(YbU _ _(YbM(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 M)E);exact Pad.
Qed.
End QaSi.
Module QaSj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QcB QaQ Qfe Qaa.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qan QbX QaT.
Import SourceSemantics.
Import Qfe.
Local Opaque guestAst Yi evaluate.
Import QRE QAr QaDS Qsr QaSf.
Lemma Ycew {F}(s:state 64 F)live kinds node child:holds(Ylx kinds live)(memory s) ->live node ->child<>n2w 0 ->YbiY(memory s)node child ->live child.
Proof.
intros G In Nz[[T C]|(T&i&Bound&C)];destruct(G node In)as(Tag&Edges);rewrite T in Tag;destruct(kinds node);try discriminate Tag.
- cbn[YET]in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
- specialize(Edges i Bound);unfold Ylm in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
Qed.
Theorem Ycex {F}(s:state 64 F)h hp(hdr:word 64)live kinds node a value:YdA s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yy ->Yb5 s YcZ YcY YG -> (Ycen(w2n hdr)a \/w2n Yy<=w2n a) ->YbiZ s node(Yjx a value).
Proof.
intros(o&d&sec&Heap&_&_&Floor&_&_&High&_&Blocks&Graph&_)In Low Fit(St&Pad&Al&Ap&Rs&Rp)Region.
assert(Above:w2n YG<=w2n a)by(destruct Region as[[A B]|A];[exact A|change(2701132496<=w2n a);change(2952790016<=w2n a)in A;lia]).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds&_);specialize(Bounds n Member);specialize(High n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
unfold Ycen in Region;subst a;rewrite Yq in Region by(pose proof(w2n_lt hp);lia).
destruct Region as[[_ Gap]|Gap];lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;rewrite Heap in P;injection P as<-;intros x Eq;change(x=a)in Eq;subst x;destruct Region as[[_ H]|H];[left;lia|right;exact H].
- intros _ st pad S P;rewrite St in S;injection S as<-;rewrite Pad in P;injection P as<-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold Yok in Over;lia.
- intros child C(Nz&_);intro Eq;apply(Away child(Ycew s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
End QaSj.
Module QaSk.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR Qan QcB QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT Qan QQ QbX QaT.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QRE QAr QaDS QaSf QaSj QaA Qo6 Qa8M Qtr.
Lemma Ycey m low frames:packed_rlp_links m low frames ->forall p,In p frames ->low<=w2n p.
Proof.
revert low;induction frames as[|q rest IH];intros low Links p Inside;[contradiction|].
destruct Links as(Base&_&_&Tail);destruct Inside as[<-|In];[exact Base|pose proof(IH _ Tail p In);lia].
Qed.
Theorem Ycez {F}(s t:state 64 F)h hp(hdr:word 64)live kinds node sp q rest:mapped s ->YkH s sp(q::rest) ->Ya s(strlit "nd")node ->YdA s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n Yy ->Yb5 s YcZ YcY YG ->YK8 s q node ->evaluate(Yzx,s)=(None,t) ->forall a,In a(q::rest) \/Ycen(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M(_&Low&Top&Links)Nd Pool InN Below Fit Scratch Data E a Region.
change(Ya s(strlit "top")q)in Top.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:YbiZ en node(Yjx a(memory s a))).
{ apply(Ycex en h hp hdr live kinds node a(memory s a)Pool InN Below Fit Scratch).
destruct Region as[Member|T];[right;pose proof(Ycey _ _ _ Links a Member);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia|left;exact T]. }
exact(Ybia en mid node q(Yjx a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
End QaSk.
Module QaSl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR Qar QgM.
Import QaX QAT QcN QQ QbX QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QAr Qae Qpy QZH QaOf.
Import Qlc ProtectedGlobal Qa4.
Import QaSe QaSg QaSh QaSd QaSi Qo6 Qar.
Theorem Ycf0 {F}(start s t:state 64 F)hp node hdr ret:mapped start ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->YZ s ->Yn s hp ->Ya s(strlit "node")node ->w2n hdr<=w2n hp ->YcWZ s hdr ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) -> (forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->YkH head fr[fr] ->memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->Ycep fill_encoding_loop head(w2n hdr)) ->YcWZ t hdr.
Proof.
intros M At A Hp Node Low Layout Run Finish.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ycem(Yh guestFn__node_rlp_fill)s s t node hp ret Ms A Hp Node(reached_root _ _)Run)as(fr&head&post&Hit&Walk&Packed&Child&Older&Exit&Arenas& (next&Ptr&Floor&Cap)).
pose proof(Ycer fill_encoding_loop head head post(w2n hdr)fr[fr] (reached_root _ _) (path_mapped _ _ _ _ Ms Hit)Arenas ltac:(exists next;split;[exact Ptr|lia])Packed(Finish head fr Hit Packed Child Older)Walk)as Keep.
apply(Ycev s t hdr ret Ms Layout Run);destruct Layout as(base&_&_&_&_&Tab).
apply(YqT s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(YbU _ _(YbM(strlit "bs")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)s t _(proj1 Ms)Run).
- intros a Above Below;rewrite Exit,Keep by exact(conj Above Below);apply Older;lia.
Qed.
End QaSl.
Module QaSm.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ.
Import Parameters.
Import QoR QgM.
Import QaX QAT QY QQ QbX QaT Qac.
Import SourceSemantics.
Local Opaque guestAst Yi evaluate.
Import QRE QAr Qae Qpy QZH QaOf.
Import QaOj Qlc ProtectedGlobal.
Import QaSd Qo6 Qa8Q Qu3 Qqu Qcc Qai QaSk QaSl Qa8M Qtr.
Definition Ycf1 {F}(start:state 64 F)h(hdr:word 64)lo:=forall s hp live kinds node,reached QG.entry_call start(Yh guestFn__node_rlp_fill)s ->lo<=clock s ->YdA s h hp live kinds ->live node ->Ya s(strlit "node")node ->memory s(node+n2w 8)%w=Word(n2w 0) ->YcWZ s hdr ->forall z rv,evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return rv),z) ->forall head fr,reached(Yh guestFn__node_rlp_fill)s fill_encoding_loop head ->YkH head fr[fr] ->memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->forall u sp q rest popped mid,reached fill_encoding_loop head YZE u ->YkH u sp(q::rest) ->reached YZE u YW7 u ->evaluate(YW7,u)=(None,popped) ->evaluate(Yzx,u)=(None,mid) ->exists hp' local_live local_kinds nd,YdA u h hp' local_live local_kinds/\local_live nd/\Ya u(strlit "nd")nd/\w2n hp'<=w2n Yy/\YK8 u q nd.
Theorem Ycf2 {F}(start:state 64 F)h hdr lower:mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ycf1 start h hdr lower ->forall en,lower<=clock en ->YcWf start h hdr en.
Proof.
intros M Base Low Prior Saved Inputs en Time z hp live kinds node rv At Pool In Nd Miss Layout E.
assert(Heap:Yn en hp)by(destruct Pool as(o&d&sec&P&_);exact P).
assert(Floor:w2n hdr<=w2n hp)by(destruct Pool as(o&d&sec&_&_&_&R&_);lia).
apply(Ycf0 start en z hp node hdr rv M At(Yme start en(Yh guestFn__node_rlp_fill)lower M Base Prior Saved eq_refl At Time)Heap Nd Floor Layout E).
intros head fr Hit Packed Child Older u sp q rest Site Stack popped Actual Pop mid Run a Region.
destruct(Inputs en hp live kinds node At Time Pool In Nd Miss Layout z rv E head fr Hit Packed Child Older u sp q rest popped mid Site Stack Actual Pop Run)as(next&lv&kd&nd&Pu&Member&N&Fit&Data).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Hit Site))as Global.
exact(Ycez u mid h next hdr lv kd nd sp q rest(path_mapped _ _ _ _ M Global)Stack N Pu Member Low Fit(Ybf3 start u YZE M Base eq_refl Global)Data Run a Region).
Qed.
End QaSm.
Module QaSn.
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
Import QN QT QU QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiR Qae Qad QaN.
Import QaSN QaSC QaIw QcQ Qd0.
Lemma Ycf3 {F}(s:state 64 F)j n:j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->eval s(Yc8f "nwd")=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I Nn;cbn[Yc8f loc eval];rewrite I,Nn;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold YeS in*;change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in*by lia.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64))), (N.ltb_spec j n);try reflexivity;lia.
Qed.
Theorem Ycf4 {F}(s t:state 64 F)base hp j n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+n*16<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->n<=2^32 ->Ycda s base n j(w2n hp) ->evaluate(YcdH,s)=(None,t) ->exists top,Yn t top/\w2n hp<=w2n top<=w2n Yy/\Ycda t base n n(w2n top) /\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Room Arr I Nn Le Bound Prefix Run.
change(evaluate(While(Yc8f "nwd")YcdL,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ycf3 s j n Le Bound I Nn)in Run.
destruct(j<?n)eqn:Cmp.
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Run;injection Run as<-;apply N.ltb_ge in Cmp;assert(j=n)by lia;subst j.
exists hp;split;[exact H|split;[lia|split;[exact Prefix|auto]]]. }
apply N.ltb_lt in Cmp;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcdL,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfU YcdL eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ycdc(dec_clock s)z hp base j n M H Cap Room Arr I Cmp Prefix Step)as(Pz&G&Grow&Limit&Iz&Older).
set(next:=Yac hp(n2w 64))in*.
assert(Hz:Yn z next)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Nz:Ya z(strlit "nwd")(n2w n))by(unfold Ya;rewrite(Ybg(strlit "nwd")YcdL eq_refl _ _ _ Step Logic.I);exact Nn).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YI _ _ _ _ Step M)Hz Limit ltac:(lia)Az Iz Nz ltac:(lia)Bound Pz Run)as(top&Ht&Limits&Pt&Keys&Low).
exists top;split;[exact Ht|split;[lia|split;[exact Pt|split]]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;exact(eq_trans(Low a Old)(Older a Old)).
Qed.
End QaSn.
Module QaSo.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiR Qae Qad.
Import QaSM QaSN QaSC QaIw Qd0.
Theorem Ycf5 {F}(s t:state 64 F)base hp j:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n base<=w2n hp ->j<=w2n hp ->FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->Ya s(strlit "i")(n2w j) ->evaluate(YcdH,s)=(None,t) ->exists top,Yn t top/\w2n hp<=w2n top<=w2n Yy/\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j M H Cap Low J Arr I Run.
change(evaluate(While(Yc8f "nwd")YcdL,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(Yc8f "nwd"))as[[[w]| |]|];try discriminate Run.
destruct(negb _);[|injection Run as<-;exists hp;split;[exact H|split;[lia|auto]]].
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcdL,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfU YcdL eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(YcdY(dec_clock s)z hp base(n2w j)M H Cap Arr I Step)as(size&Size&G&Grow&Limit&Iz&_&_&Older).
rewrite word_add_n2w in Iz;rewrite word_mul_n2w in Older;fold(YcdZ base j)in Older.
assert(Fit:w2n base+(j+1)*16<dimword 64)by(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(Ycdb base(j+1)j ltac:(lia)Fit)as(A&B).
set(next:=Yac hp(n2w 64))in*.
assert(Hz:Yn z next)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;exact Arr).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1) (YI _ _ _ _ Step M)Hz Limit ltac:(lia)ltac:(lia)Az Iz Run)as(top&Ht&Limits&Keys&Before).
exists top;split;[exact Ht|split;[lia|split]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence||reflexivity.
- intros a Old;rewrite Before by exact Old;apply Older;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End QaSo.
Module QaSp.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qad QaN QaSC QTP Qac Qh7 QaS QbX QcN QJ Qd0 QaA QaSo.
Theorem Ycf6 {F}(s t:state 64 F)hdr wd ret:mapped s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->evaluate(Yyu,s)=(Some(panSem.Return ret),t) ->exists base top count u last,reached Yyu s YOs u/\ evaluate(YOs,u)=(Some(panSem.Return ret),last) /\ eval s(YjY(strlit "pl")56)=Some(ValWord count) /\ FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\Ya u(strlit "nwd")count/\Ya u(strlit "wr")wd/\ Yn u top/\w2n hdr<=w2n base<=w2n top/\w2n top<=w2n Yy/\ (YcO s hdr ->YcO u hdr).
Proof.
intros M Floor D Run.
destruct(YcdJ s t hdr wd ret M Floor D Run)as(n&base&hp&head&last&Hit&Phase&Val&I&Nn&W&Array&Hp&Low&Room&Cap&Table).
change(evaluate(Seq YcdH YOs,head)=(Some(panSem.Return ret),last))in Phase.
destruct(QaA.YdO YcdH _ head last ret(fun x y v X=>YfU YcdH eq_refl x y _ X)Phase)as(u&Loop&Tail).
destruct(Ycf5 head u base hp 0(path_mapped _ _ _ _ M Hit)Hp Cap ltac:(lia)ltac:(lia)Array I Loop)as(top&Ht&TRange&Keys&Older).
exists base,top,n,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split;[exact Val|split]]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:Ya u(strlit "nwd")n)by(unfold Ya;rewrite(Ybg(strlit "nwd")YcdH eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:Ya u(strlit "wr")wd)by(unfold Ya;rewrite(Ybg(strlit "wr")YcdH eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[lia|split;[lia|]]]]].
intro Tab;apply(YqT head u hdr hdr(Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
Qed.
End QaSp.
Module QaSq.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QbX QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import QoR.
Import Parameters.
Import QoR QaQ QaS.
Import Parameters.
Import QoR QgM.
Import QaX QAT QY QaS QcN QQ QbX Qaw QaT Qah Qac.
Import SourceSemantics.
Import QTP QaB.
Local Opaque guestAst Yi evaluate.
Import QAr Qpy QZH Qdi QaA Qai Qak QaS9 QaSA Qh7 QgV QaSD QiR QaSp QaSm.
Theorem Ycf7 input ctxt s0 k s t hdr wd ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yyu s ->YaJ(w2n hdr)(globals s) ->Ya s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->evaluate(Yyu,s)=(Some(panSem.Return ret),t) ->exists u last,reached Yyu s YMQ u/\evaluate(YMQ,u)=(Some(panSem.Return ret),last) /\ YaJ(w2n hdr)(globals u) /\(YcO s hdr -> (eval s(YjY(strlit "pl")56)=Some(ValWord(n2w 0)) ->YcO u hdr) /\ (forall lower,lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall h,w2n hdr<=w2n h ->Ycf1 start h hdr lower) ->YcO u hdr)).
Proof.
intros D start At Floor W Low Fit E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycf6 s t hdr wd ret(path_mapped _ _ _ _ M At)Floor W E)as(base&top&n&b&last&Hit&Phase&Count&Arr&Nn&Wb&Hp&Before&Limit&Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(YaG(Call(Some(None,None))(strlit "build_mpt_indexed")args)YMQ b last ret eq_refl Phase)as(u&Call&Tail).
assert(Next:reached Yyu s YMQ u)by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(Yxt _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:YaJ(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(Ycd4 b u args(w2n hdr)(proj1 Mb)Credit Call)|]]].
intro Tab;specialize(Table Tab);split.
- intro Empty;rewrite Empty in Count;injection Count as<-.
exact(YcdK b u(Var Global(strlit "wd_rlp_slices"))(Var Local(strlit "nwd"))(Var Local(strlit "wr"))wd hdr Mb Credit Table Nn Wb Low Fit Call).
- intros lower Cut Prior Saved Fill.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Enter:reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
assert(O:Ya entry(strlit "out")wd)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
eapply(Ycd5 input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved(fun h L=>Ycf2 start h hdr lower M(Yaa _ _ _ D)L Prior Saved(Fill h L))Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End QaSq.
Module QaSr.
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
Import QN QT QU QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad Qae QaSO Qd0 QaOH.
Theorem Ycf8 {F}(s t:state 64 F)base hp j n:mapped s ->Ya s(strlit "arr")base ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->n<=j<=5 ->Yn s hp ->w2n hp<=w2n Yy ->w2n base+80<=w2n hp ->Ycdd s base n(w2n hp) ->evaluate(YcVl,s)=(None,t) ->exists top count,count<=5/\Ya t(strlit "arr")base/\Ya t(strlit "n")(n2w count) /\Yn t top/\ w2n hp<=w2n top<=w2n Yy/\Ycdd t base count(w2n top) /\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j n;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->hp j n M Arr I Nn B H Cap Room Prefix Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 5)):exp 64).
change(evaluate(While g YcVm,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On.
2:{ injection Run as<-;exists hp,n;split;[lia|split;[exact Arr|split;[exact Nn|split;[exact H|split;[lia|split;[exact Prefix|auto]]]]]]. }
assert(Lt:j<5).
{ destruct(N.eq_dec j 5)as[->|Ne];[|lia].
unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate On. }
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(YcVm,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(YfU YcVm eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(Ycde(dec_clock s)z base hp n M Arr Nn ltac:(lia)H Cap Room Prefix Step)as(next&c&Len&Nz&Pz&Hz&Lz&Keys&Older).
pose proof(YqD(strlit "i")YcVm 1(proj2 request_counter_checks)(dec_clock s)(n2w j)I)as Iz.
rewrite Step in Iz;change(Ya z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
pose proof(YqD(strlit "arr")YcVm 0 eq_refl(dec_clock s)base Arr)as Az.
rewrite Step in Az;change(Ya z(strlit "arr")(base+n2w 0)%w)in Az;rewrite(proj1 WORD_ADD_0)in Az.
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia)z eq_refl next(j+1)c(YI _ _ _ _ Step M)Az Iz Nz ltac:(lia)Hz ltac:(lia)ltac:(lia)Pz Run)as(top&count&Bound&At_&Nt&Ht&Range&Pt&Kg&L).
exists top,count;split;[exact Bound|split;[exact At_|split;[exact Nt|split;[exact Ht|split;[lia|split;[exact Pt|split]]]]]].
- intros key K;exact(eq_trans(Kg key K)(Keys key K)).
- intros a Low;exact(eq_trans(L a Low)(Older a Low)).
Qed.
End QaSr.
